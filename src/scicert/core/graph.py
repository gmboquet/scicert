from .errors import require
from .budget import Budget
from .codec import digest

REF_FIELDS={'digest','kind','schema_version'}
ATTACHMENT_FIELDS={'sha256','bytes','media_type'}
def references(value):
    stack=[value]
    while stack:
        item=stack.pop()
        if type(item) is dict:
            if set(item)==REF_FIELDS:yield item
            else:stack.extend(reversed(list(item.values())))
        elif type(item) is list:stack.extend(reversed(item))

class ObjectGraph:
    def __init__(self,bundle,budget=None):
        self.budget=budget or Budget();self.objects={};self.hash_errors=set()
        entries=bundle['objects'];require(len(entries)<=self.budget.limits.objects,'RESOURCE_LIMIT')
        for entry in entries:
            self.budget.tick();key=entry['digest'];require(key not in self.objects,'DUPLICATE_OBJECT')
            self.objects[key]=entry['object']
            if digest(entry['object'],self.budget.limits)!=key:self.hash_errors.add(key)
        self.edges={key:list(references(o['payload'])) for key,o in self.objects.items()}
        inventory={}
        for attachment in bundle['attachments']:
            key=attachment['sha256'];require(key not in inventory,'DUPLICATE_ATTACHMENT');inventory[key]=attachment
        self.attachment_edges={}
        for key,obj in self.objects.items():
            stack=[obj['payload']]
            while stack:
                self.budget.tick();item=stack.pop()
                if type(item) is dict:
                    if set(item)==ATTACHMENT_FIELDS:
                        require(inventory.get(item['sha256'])==item,'ATTACHMENT_INVENTORY_MISMATCH')
                        self.attachment_edges.setdefault(key,set()).add(item['sha256'])
                    else:stack.extend(item.values())
                elif type(item) is list:stack.extend(item)
    def resolve(self,reference):
        key=reference['digest'];require(key in self.objects,'MISSING_REFERENCE',key)
        require(key not in self.hash_errors,'HASH_MISMATCH',key)
        obj=self.objects[key]
        require((obj['kind'],obj['schema_version'])==(reference['kind'],reference['schema_version']),'REFERENCE_TYPE',key)
        return obj['payload']
    def order(self,root):
        done=set();active=set();order=[];stack=[(root,False)]
        while stack:
            self.budget.tick();r,leaving=stack.pop();key=r['digest']
            if leaving:active.remove(key);done.add(key);order.append(key);continue
            self.resolve(r);require(key not in active,'DEPENDENCY_CYCLE',key)
            if key in done:continue
            require(len(active)<self.budget.limits.graph_depth,'RESOURCE_LIMIT')
            active.add(key);stack.append((r,True))
            stack.extend((p,False) for p in reversed(sorted(self.edges[key],key=lambda x:x['digest'])))
        return order
    def dependency_identities(self,root):
        """Return the exact object and attachment references reachable from a root."""
        keys=self.order(root)
        identities=set(keys)
        for key in keys:
            identities.update(self.attachment_edges.get(key,()))
        return identities
    def inventory_reachable(self,roots):
        """Pure structural reachability: malformed edges are diagnosed per root."""
        seen=set();stack=[r['digest'] for r in roots]
        while stack:
            self.budget.tick();key=stack.pop()
            if key in seen or key not in self.objects:continue
            seen.add(key);stack.extend(x['digest'] for x in self.edges[key])
        require(seen==set(self.objects),'UNREACHABLE_OBJECT')
