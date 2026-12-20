# Indago verification for One Split, How Many Ways?

Checked [revision 3671ecd7](https://github.com/ae-hackathons/one-split/tree/3671ecd72c7da305652ba829fba36d45fbc0061f) with Lean and Mathlib 4.19.0.

## Local kernel replay

Indago’s local Lean checker passed 133 theorem declarations in 11 modules. No checked module had a kernel rejection. The theorem dependencies used only standard Lean axioms.

The local run used [Indago’s Check.lean](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean) on macOS. Each source was compiled in dependency order. The checker read the compiled modules as data and replayed the declarations in Lean’s kernel. This checks the formal statements as written. Establishing whether they capture the claims in the paper requires a separate review.

No hosted paper verdict is available for this revision.

| Module | Theorem declarations |
|---|---:|
| [Marriage.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Marriage.lean) | 17 |
| [Fractional.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Fractional.lean) | 16 |
| [Layers.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Layers.lean) | 31 |
| [Symmetry.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Symmetry.lean) | 8 |
| [Paths.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Paths.lean) | 11 |
| [Cube.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Cube.lean) | 18 |
| [Down.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Down.lean) | 5 |
| [Chains.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Chains.lean) | 9 |
| [Stumps.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Stumps.lean) | 11 |
| [Indexed.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Indexed.lean) | 3 |
| [Literal.lean](https://github.com/ae-hackathons/one-split/blob/3671ecd72c7da305652ba829fba36d45fbc0061f/Literal.lean) | 4 |
| **Total** | **133** |
