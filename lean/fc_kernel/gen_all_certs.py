#!/usr/bin/env python3
"""
Batch pure-kernel Lean 4 proof-term generator for all 21 Milestone-2 certificates
plus the 12 compact Phase-3 polyhedra certificates (W_5^+, M_8^+, Grid3x3^+).
Also emits graph-isomorphism orbit witness tables for Landmarks.lean!
"""

import os
import sys
from gen_certs import compile_cert

CERT_DIR = "/home/bcdennis/.gemini/antigravity/brain/c223417b-3605-4db0-bcce-0015c58d28c9/scratch/certs"
CLIMBER_B1 = "/home/bcdennis/.gemini/antigravity/brain/c223417b-3605-4db0-bcce-0015c58d28c9/scratch/climber/certs_batch1"
OUT_DIR = "/home/bcdennis/.gemini/antigravity/brain/c223417b-3605-4db0-bcce-0015c58d28c9/scratch/lean_kernel/FcKernel/Certs"

ORIG_CERTS = [
    "COVER_K4", "K4_minus_e_p",
    "COVER_K23", "K23_minus_e_p",
    "COVER_W4", "W4_rim_p", "W4_spoke_p",
    "COVER_Prism", "Prism_tri_p", "Prism_rung_p",
    "COVER_K33", "K33_minus_e_p",
    "K5_p",
    "COVER_Q3", "COVER_Q3_e",
    "Q3_adj_p", "Q3_par_p", "Q3_skew_p", "Q3_anti_p",
    "COVER_Q3_skew", "COVER_Q3_anti",
]

CLIMBER_COMPACT_CERTS = [
    "COVER_W5", "W5_rim_p", "W5_spk_p",
    "COVER_M8", "M8_rim_p", "M8_rng_p",
    "COVER_Grid3x3", "Grid3x3_x4_0", "Grid3x3_rim_p", "Grid3x3_spk_p", "Grid3x3_v0_p", "Grid3x3_v1_p",
]

def main():
    chunk_size = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    all_mods = []
    for name in ORIG_CERTS:
        path = os.path.join(CERT_DIR, name + ".cert")
        mods, root = compile_cert(path, OUT_DIR, name, chunk_size=chunk_size)
        all_mods.extend(mods)
        print(f"  [ORIG]    {name:16s} -> {len(mods):2d} mod(s), need={root[1]:2d}")
    for name in CLIMBER_COMPACT_CERTS:
        path = os.path.join(CLIMBER_B1, name + ".cert")
        mods, root = compile_cert(path, OUT_DIR, name, chunk_size=chunk_size)
        all_mods.extend(mods)
        print(f"  [CLIMBER] {name:16s} -> {len(mods):2d} mod(s), need={root[1]:2d}")
    print(f"TOTAL: {len(ORIG_CERTS) + len(CLIMBER_COMPACT_CERTS)} certificates -> {len(all_mods)} Lean modules.")

if __name__ == "__main__":
    main()
