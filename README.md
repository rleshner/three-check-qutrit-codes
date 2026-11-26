# Counting three-check qutrit stabilizer codes of distance two

**How many ways can five qutrits encode two logical qutrits and recover from losing any one of the five?** Up to permutations of the sites and independent Clifford operations on each site, there are **eight** stabilizer codes. Seven are pure. The eighth fixes one qutrit and stores the information in the other four.

The paper gives an exact count at every length $n \geq 4$ for codes with three independent checks. It gives 22 classes at six sites and 12,888 at twelve.

**[Read the paper (PDF)](paper/three-check-qutrit-codes.pdf)** · [All-length theorem in Lean](proof/FiveQutritCodes/Collinear.lean) · [Eight five-site representatives](proof/representatives.json)

**Author:** Robert Leshner. All work presented in the paper was completed by OpenAI Astra 6.2, including the proofs, computations, Lean formalization, and writing.

## What the proof covers

Lean proves the classification and the all-length counting identity in the symplectic stabilizer model. At five sites it constructs a bijection between the eligible equivalence classes and eight explicit representatives. The paper derives a rational generating function from the identity. Lean checks its coefficients through twelve using the cycle frequencies supplied by the computation. [Classification](proof/FiveQutritCodes/GeneralClassification.lean) · [Five-site bijection](proof/FiveQutritCodes/Classification.lean) · [Coefficient check](proof/FiveQutritCodes/AffineCoefficients.lean)

## Reproduce the result

From a clone of this repository, use [elan](https://lean-lang.org/install/) and Python 3.9 or later. The project pins Lean 4.24.0 and uses the Python standard library.

```sh
cd proof
lake build
lake exe checkCensus
python3 -B affine_series.py --max-sites 12
```

The Python command independently computes the counts two ways and compares them at every length shown in the paper. Set `--max-sites 50` for the longer check. To reproduce the five-site result from Danielsen’s public catalog, run `python3 -B check_danielsen.py` from the same directory.

The editable [LaTeX manuscript](paper/three-check-qutrit-codes.tex) and [bibliography](paper/references.bib) are in `paper/`. Running `tectonic three-check-qutrit-codes.tex` in that directory rebuilds the PDF.
