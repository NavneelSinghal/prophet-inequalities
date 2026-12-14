"""Generate candidate pass counts in preorder for the Lean checker.
0 means split. Other bytes are 1 + number of forward steps at a leaf.
The proof checks all tests and derives both children itself.
"""
from pathlib import Path
from subprocess import run
from random_grid import grid
from window_work import change, compile_cpp, work

def generate():
    source = Path(__file__).resolve().parents[1] / 'inputs/secretary/prices/exclude.cpp'
    src = source.read_bytes().decode()
    code=grid(src)
    code=change(code,'bool visit(Box r,int dep=0,State st={}){',
        '''#include <vector>
std::vector<unsigned char> trace;
bool visit(Box r,int dep=0,State st={}){
 trace.push_back(0);''')
    code=change(code,'if(p.closes(dep,st)){ok.add(cur);','if(p.closes(dep,st)){trace.back()=1+cur.it;ok.add(cur);')
    code=change(code,' return pass?0:1;',r''' if(pass)cerr.write((char*)trace.data(),trace.size());
 return pass?0:1;''')
    exe=compile_cpp(code,'replay-price-tree',False)
    res=run([exe,'3','25','6','8','4','2','1','0','1'],capture_output=True,timeout=125)
    print(res.stdout.decode(),flush=True)
    if res.returncode:
        raise ValueError(res.stderr[:400])
    data=res.stderr
    assert len(data)==940801 and data.count(0)==470400 and max(data)<=26
    path=work/'price-tree-3-25-6-8-4-2-1.bin'
    if not path.exists():
        path.write_bytes(data)
    assert path.read_bytes()==data
    return data

if __name__=='__main__':
    generate()
