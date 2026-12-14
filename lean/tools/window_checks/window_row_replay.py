"""Generate both profile and mesh data for the two window recurrences."""
from datetime import datetime
import os
import resource
import subprocess
from time import monotonic

from window_checks import window_profile_batch as profile
from window_checks import window_mesh as mesh
from window_checks import window_budget as budget
from window_checks import window_prefix as prefix
from window_checks import window_discount_batch as discount
from window_checks.window_log_knots import generate as logs
from window_work import write,work

def emit(i):
    for recipe,letter in [(profile,'P'),(mesh,'M'),(budget,'B'),(prefix,'R'),(discount,'D')]:
        recipe.root.mkdir(exist_ok=True)
        write(recipe.root/f"{letter}{i:03}.lean",recipe.generate(i))
    write(discount.root/f"Join{i:03}.lean",discount.complete(i))

def run(args):
    work.mkdir(parents=True,exist_ok=True)
    for i,name in enumerate(("sharp","base")):
        path=work/f"U{i}r6"
        if not path.exists():
            from window_initial import polygon
            upper,_=polygon(name,rounds=6)
            write(path," ".join(map(str,upper)))
    logs()
    env={**os.environ,'LEAN_NUM_THREADS':str(args.threads)}
    for i in range(args.start,args.end):
        ts=monotonic()
        emit(i)
        if args.emit_only:
            continue
        name=f"ProphetSecretary.Proofs.Windows.DiscountChecks.Join{i:03}"
        print(datetime.now().isoformat(timespec="seconds"),"checking",name,flush=True)
        result=subprocess.run([args.lake,'build',name],env=env)
        peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(datetime.now().isoformat(timespec="seconds"),name,
              round(monotonic()-ts,1),"seconds",peak,"KiB peak so far",
              "exit",result.returncode,flush=True)
        result.check_returncode()
