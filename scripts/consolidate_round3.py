"""Merge the retained real compiler records for this research checkpoint."""
from pathlib import Path
import subprocess,sys
root=Path(__file__).resolve().parents[1]
names=['lean_verification','lean_additional_verification','analytic_high_precision_verification','lean_high_degree_attempts','lean_entrypoint_verification','lean_chunked_verification','lean_named_rows_verification','lean_serial_verification','modular_etimes_round3_audit','modular_matrix_round3_audit','integer_errors_round3_audit','dual_generic_round3_audit','dual_data_round3_audit','dual_certificates_round3_audit','dual_unconditional_round3_audit','dual_split_round3_audit','dual_final_round3_audit','dual_chunked_round3_audit','entrypoint_round3_audit']
paths=[str(root/'results'/(n+'.json')) for n in names if (root/'results'/(n+'.json')).exists()]
subprocess.run([sys.executable,str(root/'scripts/finalize_lean_results.py'),*paths],check=True,cwd=root)
