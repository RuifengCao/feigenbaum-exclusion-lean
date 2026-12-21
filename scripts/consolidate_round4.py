"""Consolidate all retained per-module compiler records, excluding derived manifests."""
from pathlib import Path
import json,subprocess,sys
root=Path(__file__).resolve().parents[1]
paths=[]
for path in sorted((root/'results').glob('*.json')):
    if path.name in {'lean_final_audit.json','lean_all_attempts.json'}:continue
    value=json.loads(path.read_text())
    if isinstance(value,list) and value and all(isinstance(r,dict) and 'module' in r and 'exit_code' in r and 'source_sha256' in r for r in value) and ('audit' in path.stem or 'verification' in path.stem or 'attempts' in path.stem):paths.append(str(path))
subprocess.run([sys.executable,str(root/'scripts/finalize_lean_results.py'),*paths],cwd=root,check=True)
