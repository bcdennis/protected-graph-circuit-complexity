#!/usr/bin/env python3
"""Save clean Round-5 verification log and print final SHA-256 manifest for audit_ledger.md."""
import hashlib
import os
import shutil

SRC_FAST_LOG = "/home/bcdennis/.gemini/antigravity/brain/b4e0ed0d-155a-400a-bd73-fe0f4f56418d/.system_generated/tasks/task-379.log"
SRC_MON_LOG = "/home/bcdennis/.gemini/antigravity/brain/b4e0ed0d-155a-400a-bd73-fe0f4f56418d/.system_generated/tasks/task-380.log"
SRC_FC_LOG = "/home/bcdennis/.gemini/antigravity/brain/b4e0ed0d-155a-400a-bd73-fe0f4f56418d/.system_generated/tasks/task-340.log"

SCRATCH = "/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch"
AUDIT = os.path.join(SCRATCH, "r5_audit")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


os.chmod(os.path.join(AUDIT, "verify_round5_all.sh"), 0o755)
shutil.copyfile(SRC_FAST_LOG, os.path.join(AUDIT, "round5_verify_fast.log"))
shutil.copyfile(SRC_MON_LOG, os.path.join(AUDIT, "round5_verify_lrat_mon.log"))
shutil.copyfile(SRC_FC_LOG, os.path.join(AUDIT, "round5_verify_lrat_fc.log"))

for rel in [
    "r5_audit/verify_round5_all.sh",
    "r5_audit/round5_verify_fast.log",
    "r5_audit/round5_verify_lrat_mon.log",
    "r5_audit/round5_verify_lrat_fc.log",
    "r5_audit/audit_ledger.md",
    "r5_audit/hostile_audit_tools.py",
    "r5_f7/README_R5_F7.md",
]:
    p = os.path.join(SCRATCH, rel)
    print(f"{sha256_file(p)}  {rel} ({os.path.getsize(p):,} bytes)")
