"""Prepare the IID upper-bound verifier for the polynomial barrier calculation."""
from hashlib import sha256
from pathlib import Path


def certificate_program():
    # Verify the four inputs before assembling the numerical program.
    hashes = {
        "core/checks.py": "2ba5799564442d105db26dd27ad6019ba85ad6f71cbb5b0c2864905123db0af8",
        "core/interval48.py": "00e59ff62baaa9019354cd1e70221f78f56b273b9c18878fc52aba87688f326b",
        "upper/verify.py": "0ec010008267e36274b93a9ab3f1e2f94a4698a34c3cf1ae8e0edeac0047c674",
        "upper/quantile.json": "f1a7af3739289fb47a34c8c63820a87df98ea10a40e52fc53722a5fcfc7c8997",
    }
    files = []
    folder = Path(__file__).resolve().parents[2] / "inputs/secretary/iid"
    for name, digest in hashes.items():
        data = (folder / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Unrecognized certificate file {name}")
        files.append(data.decode())
    checks, interval_code, upper, quantile = files
    upper = upper.split("if __name__")[0]
    upper = upper.replace("(Path(__file__).parent / 'quantile.json').read_text()", "quantile")
    upper = upper.replace(
        "        a, b = solution_coefficients(start,",
        "        deg = choose(vv, uu, a, b, h.hi)\n"
        "        aa, bb = a[deg+1], b[deg+1]\n"
        "        a, b = solution_coefficients(start,",
    ).replace(
        "            return (V_star +",
        "            counts[0, 0] += 1\n            return (V_star +",
    )
    program = "\n".join(
        line for line in (checks + interval_code + upper).splitlines()
        if not line.startswith(("from core.", "sys.path.", "from pathlib"))
    )
    return program, quantile
