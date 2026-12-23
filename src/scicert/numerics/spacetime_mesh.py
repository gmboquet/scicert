"""Exact convex intersections in a two-space, one-time finite-volume mesh."""
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush

from scicert.core.errors import require

ZERO = Fraction(0)


def _sub(a, b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def _dot(a, b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def _cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def _det(a, b, c, origin):
    return _dot(_sub(a,origin), _cross(_sub(b,origin),_sub(c,origin)))


@dataclass(frozen=True)
class Element:
    cell: str
    vertices: tuple
    faces: tuple
    planes: tuple
    lower: tuple
    upper: tuple
    volume: Fraction

    @classmethod
    def from_vertices(cls, cell, vertices, budget):
        volume = budget.fraction(abs(_det(*vertices))/6)
        require(volume > 0, "SPACETIME_DEGENERATE_ELEMENT")
        faces, planes = [], []
        for opposite in range(4):
            face = [p for i,p in enumerate(vertices) if i != opposite]
            a,b,c = face
            normal = _cross(_sub(b,a),_sub(c,a))
            if _dot(normal,_sub(vertices[opposite],a)) > 0:
                normal = tuple(-x for x in normal)
            faces.append(tuple(face))
            planes.append((normal,_dot(normal,a)))
        axes = list(zip(*vertices,strict=True))
        return cls(cell,tuple(vertices),tuple(faces),tuple(planes),
                   tuple(map(min,axes)),tuple(map(max,axes)),volume)


def _cap(points, normal):
    """Order the cutting face using an injective planar coordinate projection."""
    drop = next(i for i,v in enumerate(normal) if v)
    axes = [i for i in range(3) if i != drop]
    def project(p):
        return p[axes[0]],p[axes[1]]
    ordered = sorted(points,key=project)
    def boundary(seq):
        chain = []
        for p in seq:
            x,y = project(p)
            while len(chain) >= 2:
                x0,y0 = project(chain[-2])
                x1,y1 = project(chain[-1])
                if (x1-x0)*(y-y0) > (y1-y0)*(x-x0):
                    break
                chain.pop()
            chain.append(p)
        return chain
    return boundary(ordered)[:-1] + boundary(reversed(ordered))[:-1]


def _cut(faces, normal, offset, budget):
    distances = {p:_dot(normal,p)-offset for f in faces for p in f}
    budget.tick(len(distances))
    if min(distances.values()) >= 0:
        return []
    if max(distances.values()) <= 0:
        return faces
    cap = {p for p,d in distances.items() if d == 0}
    kept = []
    for face in faces:
        ring = []
        for i,b in enumerate(face):
            a = face[i-1]
            da,db = distances[a],distances[b]
            if (da < 0 < db) or (db < 0 < da):
                t = da/(da-db)
                p = tuple(budget.fraction(x+(y-x)*t) for x,y in zip(a,b,strict=True))
                ring.append(p)
                cap.add(p)
            if db <= 0:
                ring.append(b)
        if len(ring) >= 3:
            kept.append(ring)
    cap_face = _cap(cap,normal)
    if len(cap_face) >= 3:
        kept.append(cap_face)
    return kept


def intersection(first, second, budget):
    """Intersect two closed tetrahedra. Shared faces and edges have zero 3-volume."""
    if first.vertices == second.vertices:
        return first.volume
    faces = first.faces
    for normal,offset in second.planes:
        faces = _cut(faces,normal,offset,budget)
        if not faces:
            return ZERO
    if faces is first.faces:
        return first.volume
    vertices = {p for face in faces for p in face}
    center = tuple(sum(axis)/len(vertices) for axis in zip(*vertices,strict=True))
    # The vertex centroid is interior for a full-dimensional convex body.
    # Each boundary triangle and the centroid form one nonoverlapping pyramid.
    volume = ZERO
    for face in faces:
        for j in range(1,len(face)-1):
            volume = budget.fraction(volume + abs(_det(face[0],face[j],face[j+1],center))/6)
    return volume


def candidates(first, second, budget):
    """Sweep bounding boxes along the least occupied axis; yield each pair once."""
    internal = second is None
    groups = (first,) if internal else (first, second)
    all_elements = [element for group in groups for element in group]
    def occupancy(axis):
        extent = max(e.upper[axis] for e in all_elements)-min(e.lower[axis] for e in all_elements)
        return sum(e.upper[axis]-e.lower[axis] for e in all_elements)/extent
    axis = min(range(3),key=occupancy)
    events = sorted((e.lower[axis],g,i) for g,group in enumerate(groups) for i,e in enumerate(group))
    active = [{} for _ in groups]
    exits = []
    for start,g,i in events:
        budget.tick()
        while exits and exits[0][0] <= start:
            _,previous,index = heappop(exits)
            del active[previous][index]
        current = groups[g][i]
        for other in active[g if internal else 1-g].values():
            budget.tick()
            if all(a < d and c < b for a,b,c,d in zip(current.lower,current.upper,other.lower,other.upper,strict=True)):
                yield (current,other) if g == 0 else (other,current)
        active[g][i] = current
        heappush(exits,(current.upper[axis],g,i))


def disjoint(elements, budget):
    for left,right in candidates(elements,None,budget):
        require(intersection(left,right,budget) == 0, "SPACETIME_OVERLAPPING_ELEMENTS")


def overlay(first, second, budget):
    """Both inputs must be internally disjoint. Check both coverage directions."""
    result = {}
    total = ZERO
    for left,right in candidates(first,second,budget):
        amount = intersection(left,right,budget)
        if amount:
            key = left.cell,right.cell
            result[key] = budget.fraction(result.get(key,ZERO)+amount)
            total = budget.fraction(total+amount)
    require(sum(e.volume for e in first) == total == sum(e.volume for e in second),
            "SPACETIME_DOMAIN_COVERAGE")
    return result
