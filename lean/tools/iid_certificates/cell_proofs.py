"""Generate and assemble the certificates for the middle-rate cells."""
import io, re
from contextlib import redirect_stdout
from iid_certificates.anchor_proofs import base, names, root, write
from iid_certificates.middle_verified_cells import emit

dest=root/'CellChecks'
original=root/'MiddleChecks'
targets=[*range(104,119),*range(85,103),*range(119,215)]

def render(name):
    old=(original/(name+'.lean')).read_text()
    head,rest=old.split('theorem checked_',1)
    head=head.replace('@[expose] public section','import '+base+'.MiddleTapeRows\nnoncomputable section\nopen Sharp.IID.Middle.Model.Rows')
    if name!='Cell085':  # Preserve the already checked initial module.
        head=head.replace('set_option maxHeartbeats 0','set_option Elab.async false\nset_option maxHeartbeats 0')
    body=[]
    for i in range(4):
        out=io.StringIO()
        with redirect_stdout(out):emit(name,i)
        namespace='Sharp.IID.Middle.Checks.'+name
        body.append(out.getvalue().split('namespace '+namespace+'\n',1)[1].rsplit('end '+namespace,1)[0])
    tail='public theorem verified :'+rest.split('theorem verified :',1)[1]
    result=head+'\n'.join(body)+tail
    checks=lambda text:sorted(re.findall(r'^theorem (checked_\w+ : .*?) :=',text,re.M))
    assert checks(old)==checks(result) and len(checks(old)) in [8,16]
    return result

def finish():
    data=(original/'All.lean').read_text()
    for name in [*names,*[f'Cell{i:03}' for i in targets]]:
        path=base+'.MiddleChecks.'+name+'\n'
        assert data.count(path)==1
        data=data.replace(path,base+('.AnchorChecks.' if name in names else '.CellChecks.')+name+'\n')
    write(dest/'All.lean',data+'\n#print axioms Sharp.IID.Middle.Checks.verified\n')
