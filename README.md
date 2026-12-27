# Descent distributions of parking outcomes with a prescribed lucky set

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology.
See [the article](paper/paper.pdf) and [LaTeX source](paper/paper.tex) for the proof, authors' roles and AI disclosure.

For every nonempty binary list, compute all six distributions by adjacent descents. The first bit describes car 1. The returned objects count distinct spot-order permutations. The cost theorem is about the stated bit-slice model. It gives no wall-time or runtime-memory guarantee for Lean.

## Reproduce the formal verification

Use Python 3.10 or later, Git and the Lean version pinned in formal/lean-toolchain. With the dependencies at the commits in formal/lake-manifest.json already built, run the following from the root. The output directory must be new.

    python3 -IBu tools/verify.py results
    python3 -IB tools/controls.py

The default paths are Elan's toolchain bin directory and formal/.lake/packages. Set LUCKY46_LEAN_BIN and LUCKY46_PACKAGES for other installations. The latter must contain the named Git checkouts with their built .lake/build/lib/lean directories. To prepare dependencies on a networked machine using Lake, enter formal and run lake exe cache get with the pinned toolchain, then return to the root. Do not change the lock file. The verification script itself runs offline.

The verifier builds all project modules from source, prints the declared types and axiom closures, replays the project with leanchecker and executes the 101 example. The auxiliary controls reconstruct parking directly on all masks through n=5. They do not enter any proof. To run other cases after building, use the same LEAN_PATH as the verifier (results/cold followed by the locked dependency libraries), then run lean -j1 --run tools/Run.lean 101 11100. Rows begin with the input and pattern. The n coefficients follow in increasing degree, printed high bit first. For 101 the six polynomials in order are z, 1+z, 1+z, 1+z, 1, 1+z.

The entry module is Lucky46.Edition. The program and proof are in formal. See [the statement map](MAPPING.md) for the roles of the modules. The paper builds with two runs of pdflatex on paper.tex using standard LaTeX packages. The PDF was built in UTC with SOURCE_DATE_EPOCH=1798329600 and FORCE_SOURCE_DATE=1.

The Apache License 2.0 in LICENSE covers the original Lean and Python code. The manuscript and its source are separate and remain under their authors' copyright. Dependencies are obtained separately under their own licenses.
