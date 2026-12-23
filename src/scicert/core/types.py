"""Decidable structural types and nominal scientific indices."""
from .errors import require,VerificationError
ZERO=(0,)*7

def unit_type(unit):
    require(type(unit) is list and len(unit)==7 and all(type(e) is int and -127<=e<=127 for e in unit),'UNIT_TYPE')
    return tuple(unit)
def type_key(ty):
    require(type(ty) is dict and type(ty.get('tag')) is str,'TYPE_SHAPE');tag=ty['tag']
    if tag in ['bool','nat']:
        require(set(ty)=={'tag'},'TYPE_FIELDS');return (tag,)
    if tag in ['quantity','interval']:
        require(set(ty)=={'tag','unit'},'TYPE_FIELDS');return (tag,unit_type(ty['unit']))
    if tag=='index':
        require(set(ty)=={'tag','extent'} and type(ty['extent']) is int and ty['extent']>0,'TYPE_FIELDS');return (tag,ty['extent'])
    if tag=='vector':
        require(set(ty)=={'tag','length','unit','frame','domain'} and type(ty['length']) is int and ty['length']>0
                and all(type(ty[key]) is str and ty[key] for key in ('frame','domain')),'TYPE_FIELDS')
        return (tag,ty['length'],unit_type(ty['unit']),ty['frame'],ty['domain'])
    if tag=='tensor':
        require(set(ty)=={'tag','rows','columns','unit','row_frame','column_frame','row_domain','column_domain'} and
                all(type(ty[k]) is int and ty[k]>0 for k in ('rows','columns'))
                and all(type(ty[key]) is str and ty[key] for key in
                        ('row_frame','column_frame','row_domain','column_domain')),'TYPE_FIELDS')
        return (tag,ty['rows'],ty['columns'],unit_type(ty['unit']),ty['row_frame'],ty['column_frame'],
                ty['row_domain'],ty['column_domain'])
    if tag=='domain':
        require(set(ty)=={'tag','identifier','frame','spatial_dimension','timed'} and
                all(type(ty[k]) is str and ty[k] for k in ('identifier','frame')) and
                type(ty['spatial_dimension']) is int and 1<=ty['spatial_dimension']<=3 and
                type(ty['timed']) is bool,'TYPE_FIELDS')
        return (tag,ty['identifier'],ty['frame'],ty['spatial_dimension'],ty['timed'])
    if tag=='physical-chart':
        require(set(ty)=={'tag','identifier','domain','meters_per_coordinate','physical_extent'} and
                all(type(ty[k]) is str and ty[k] for k in ('identifier','meters_per_coordinate')) and
                type(ty['physical_extent']) is dict and ty['physical_extent'],'TYPE_FIELDS')
        extent=[]
        for axis,bounds in sorted(ty['physical_extent'].items()):
            require(axis in ('x','y','z') and type(bounds) is dict and set(bounds)=={'lower','upper'} and
                    all(type(bounds[k]) is str for k in ('lower','upper')),'TYPE_FIELDS')
            extent.append((axis,bounds['lower'],bounds['upper']))
        return (tag,ty['identifier'],type_key(ty['domain']),ty['meters_per_coordinate'],tuple(extent))
    if tag=='function':
        require(set(ty)=={'tag','domain','codomain','regularity'} and type(ty['domain']) is str and ty['domain'] and
                ty['regularity'] in ('measurable/v1','continuous/v1','sobolev-h1/v1','h-div/v1'),'TYPE_FIELDS')
        return (tag,ty['domain'],type_key(ty['codomain']),ty['regularity'])
    if tag=='norm':
        require(set(ty)=={'tag','space','kind','weight'} and all(type(ty[k]) is str and ty[k] for k in ('space','kind')) and
                (ty['weight'] is None or type(ty['weight']) is str),'TYPE_FIELDS')
        return (tag,ty['space'],ty['kind'],ty['weight'])
    if tag=='l2-squared-transport':
        require(set(ty)=={'tag','norm','space','chart','chart_weight','physical_weight','chart_unit',
                          'physical_unit','jacobian','relation'} and
                all(type(ty[k]) is str and ty[k] for k in
                    ('norm','space','chart','chart_weight','physical_weight','jacobian','relation')) and
                ty['relation']=='physical=chart*jacobian','TYPE_FIELDS')
        return (tag,ty['norm'],ty['space'],ty['chart'],ty['chart_weight'],ty['physical_weight'],
                unit_type(ty['chart_unit']),unit_type(ty['physical_unit']),ty['jacobian'],ty['relation'])
    if tag=='energy-squared-transport':
        require(set(ty)=={'tag','norm','space','law','chart','chart_weight','physical_weight','chart_unit',
                          'physical_unit','jacobian','relation','form'} and
                all(type(ty[k]) is str and ty[k] for k in
                    ('norm','space','law','chart','chart_weight','physical_weight','jacobian','relation','form')) and
                ty['relation']=='physical=chart*jacobian' and
                ty['form']=='integral(material*driving^2)','TYPE_FIELDS')
        return (tag,ty['norm'],ty['space'],ty['law'],ty['chart'],ty['chart_weight'],ty['physical_weight'],
                unit_type(ty['chart_unit']),unit_type(ty['physical_unit']),ty['jacobian'],ty['relation'],ty['form'])
    if tag=='boundary':
        require(set(ty)=={'tag','identifier','domain','conditions'} and
                all(type(ty[k]) is str and ty[k] for k in ('identifier','domain')) and
                type(ty['conditions']) is list and ty['conditions'],'TYPE_FIELDS')
        conditions=[]
        for condition in ty['conditions']:
            require(type(condition) is dict and set(condition)=={'region','kind','value_unit'} and
                    type(condition['region']) is str and condition['region'] and
                    condition['kind'] in ('dirichlet/v1','neumann/v1'),'TYPE_FIELDS')
            conditions.append((condition['region'],condition['kind'],unit_type(condition['value_unit'])))
        return (tag,ty['identifier'],ty['domain'],tuple(conditions))
    if tag=='constitutive':
        require(set(ty)=={'tag','identifier','process','state','driving','material','flux','relation'} and
                all(type(ty[k]) is str and ty[k] for k in ('identifier','process','state','driving','material','relation')) and
                ty['process'] in ('fourier-conduction/v1','darcy-flow/v1') and
                ty['relation']=='flux=-material*driving','TYPE_FIELDS')
        return (tag,ty['identifier'],ty['process'],ty['state'],ty['driving'],ty['material'],
                type_key(ty['flux']),ty['relation'])
    if tag=='process':
        require(set(ty)=={'tag','identifier','process','state_space','flux_space','constitutive','source','residual','relation'} and
                all(type(ty[k]) is str and ty[k] for k in
                    ('identifier','process','state_space','flux_space','constitutive','relation')) and
                ty['process']=='steady-conservation/v1' and
                ty['relation']=='residual=divergence(flux)+source','TYPE_FIELDS')
        return (tag,ty['identifier'],ty['process'],ty['state_space'],ty['flux_space'],ty['constitutive'],
                type_key(ty['source']),type_key(ty['residual']),ty['relation'])
    if tag=='physical-model':
        require(set(ty)=={'tag','identifier','denotation','process','boundary'} and
                all(type(ty[k]) is str and ty[k] for k in ('identifier','denotation')),'TYPE_FIELDS')
        return (tag,ty['identifier'],ty['denotation'],type_key(ty['process']),type_key(ty['boundary']))
    if tag=='qoi':
        require(set(ty)=={'tag','identifier','model','target','functional','output_unit','relation'} and
                all(type(ty[k]) is str and ty[k] for k in ('identifier','model','target','functional','relation')) and
                ty['functional'] in ('state-integral/v1','state-l2-squared/v1') and
                ty['relation'] in ('integral(state)','integral(state^2)'),'TYPE_FIELDS')
        return (tag,ty['identifier'],ty['model'],ty['target'],ty['functional'],unit_type(ty['output_unit']),ty['relation'])
    raise VerificationError('UNSUPPORTED_TYPE',tag)
