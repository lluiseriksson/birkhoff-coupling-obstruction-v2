"""AST zero-float audit for exact verification modules.

Verifies that every audited Python file uses strictly exact arithmetic
(integers, Fraction, sympy.Rational, symbolic expressions) with:
  - zero float literals (ast.Constant with isinstance(val, float))
  - zero calls to float(...)
  - zero imports of float-only modules (math, cmath, decimal, numpy, scipy)
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath"}


def audit_file(path: pathlib.Path) -> list[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    errors: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            errors.append(f"{path.name}:{node.lineno}: forbidden float literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                errors.append(f"{path.name}:{node.lineno}: forbidden float() call")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n"}:
                errors.append(f"{path.name}:{node.lineno}: forbidden floating evaluation .{node.func.attr}()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in FORBIDDEN_IMPORTS:
                    errors.append(f"{path.name}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom) and node.module:
            top = node.module.split(".")[0]
            if top in FORBIDDEN_IMPORTS:
                errors.append(f"{path.name}:{node.lineno}: forbidden import from '{node.module}'")
    return errors


def main() -> int:
    repo = pathlib.Path(__file__).resolve().parent.parent
    targets = [
        repo / "src" / "exact_verify.py",
        repo / "tests" / "test_exact_verify.py",
    ]
    all_errors: list[str] = []
    for t in targets:
        if not t.exists():
            all_errors.append(f"Missing target file: {t}")
        else:
            all_errors.extend(audit_file(t))
    if all_errors:
        for err in all_errors:
            print("AST AUDIT FAIL:", err, file=sys.stderr)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASS: {len(targets)} files checked, 0 violations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
