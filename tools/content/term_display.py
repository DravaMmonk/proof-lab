"""Select exercises that track objects, including local parameters and witnesses."""
named = set("""
04-01 04-02 04-03 04-06 04-open 04-order 04-none 04-dependent 04-carry
05-refl 05-symm 04-04 05-congr 05-chain 05-def 05-counter
06-twice 06-four 06-apply 06-and 06-at 06-define 06-pred 06-inj 06-embed
07-option 07-bool 07-select 07-rec 07-iterate 07-induct 07-invariant
09-member 09-meet 09-map 09-relation:1 09-quot 09-chain 09-final
s2-1-step s2-1-back s2-1-inj s2-1-recur s2-1-all
s2-2-count s2-2-comm s2-2-addEq s2-2-mulEq s2-2-frame
s2-4-sign:2 s2-4-abs s2-4-square s2-5-dense:3
s2-6-strong s2-6-list s2-6-fix s2-6-parity s2-6-shrink s2-6-sqrt:2
""".split())


def configure(level):
    key = level['id']
    for task in level['tasks']:
        presentation = task['presentation']
        if key in named or key + ':' + task['taskId'] in named:
            presentation['showTerms'] = True
        else:
            presentation.pop('showTerms', None)
        if key == '07-option':
            for case in [task, *task['additionalCases']]:
                case['outputs'][0]['term'] = 'Option.some ' + case['inputs'][0]['term']
        if key == 's2-6-fix' and task['taskId'] == '2':
            task['inputs'][0]['label'] = 'bits'
