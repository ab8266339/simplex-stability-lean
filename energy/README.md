# Individual and average energy constraints in Gaussian simplex coding

This self-contained Lean project accompanies *Rigidity and Stability of Simplex Codes under Individual and Average Energy Constraints*. It uses the same Lean and Mathlib versions as the [existing stability library](../lean/PROOF_MAP_GLOBAL.md) but can be checked separately. Its proofs concern selected steps in the stability and average-energy arguments.

## Which results are checked?

| Source | Connection to the manuscript | Inputs and scope |
| --- | --- | --- |
| [Individual.lean](SimplexEnergy/Individual.lean) | Section V-B, lifting and centering | Proves the lifted Gram and column-sum identities, the slack-square bound and the centered trace formula. The joint lower-bound transfer takes the lifted lower estimate and decoder monotonicity as hypotheses. |
| [Redistribution.lean](SimplexEnergy/Redistribution.lean) | Section VI-A and VI-C, equations (15) and (18) | Proves the unique split of a symmetric, centered trace-zero perturbation into the energy component and a hollow remainder. The energy component is written entrywise for a zero-sum vector. The pair-square identity counts ordered pairs twice. |
| [Boundary.lean](SimplexEnergy/Boundary.lean) | Section VI-D, equation (21) | Verifies the real constant bounds, the pointwise polynomial inequality, the elimination of two moments, the five- and six-message signs and their extension to the other message counts. The moment equations and the recurrence are explicit inputs to the corresponding reductions. |
| [Crossing.lean](SimplexEnergy/Crossing.lean) | Section VI-D, equation (20) and the comparison at zero amplitude | Proves strict decrease of the rescaled integral for a continuous kernel with one prescribed change of sign and integrable tilts. It proves the strict weighting inequality separately. The root theorem assumes continuity, strict decrease, a positive start and a negative test value. |

The sign and root results are conditional. The Gaussian hypotheses, integration by parts, analytic differentiation of the decoding functional, realization of the local extrema, and large-alphabet limit are supplied in the paper. This project does not certify Theorems 2 or 4 or Corollary 9 end to end. No numerical quadrature result is used by the Lean proofs. The older stability library covers other results under its own hypotheses. The original [equality-case companion](https://github.com/Tongji708A/simplex-uniqueness-lean/tree/v1.0) is separate.

## Reproduce the checks

From this directory, with Lean installed through elan, Git and Python 3.10 or later available, run

~~~sh
lake update
lake exe cache get
lake env python verify.py
~~~

The toolchain is Lean 4.31.0. Mathlib is pinned to `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.
The verifier compiles the four modules and the aggregate entry point in a fresh temporary directory at trust level zero with warnings treated as errors. It checks the source hashes and runs `#print axioms` on all 25 theorem declarations and 12 definitions in those sources. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The results are compared with [verification.json](verification.json).

## Provenance

The authors chose the questions and supplied the initial mathematical sketches. OpenAI Codex assisted with developing the arguments and writing these Lean files and the verifier. The Lean kernel checks the statements as formulated, including their hypotheses. Relating those statements to the full analysis remains a mathematical judgment.
