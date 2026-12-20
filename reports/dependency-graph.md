# Proof dependency graph

The dependency graph separates the manuscript's mathematical reductions from the arithmetic
inputs that are supplied as contracts.

```mermaid
flowchart TD
  A[Presented number field or finitely generated subring]
  B[Effective curve decomposition]
  C[Finite exceptional set and local tests]
  D[Genus zero: conic and parameter branch]
  E[Genus one: Selmer, rank, Mordell-Weil generators]
  F[Genus at least two: effective height bound]
  G[Positive-genus existence oracle D₂⁺]
  H[Two-variable existence D₂]
  I[Rank algorithm]
  J[Complete classification over K]
  K[Effective S-unit and residue algorithms]
  L[Complete classification over A]
  S[Primary Selmer stability (S)]
  HH[Height input (H)]

  A --> B
  B --> C
  B --> D
  B --> E
  B --> F
  G --> H
  G --> I
  HH --> F
  S --> E
  I --> E
  E --> J
  F --> J
  D --> J
  C --> J
  HH --> J
  J --> L
  K --> L
  C --> L
```

## Read the arrows precisely

- The curve decomposition, local stability, fibre deletion, conic branch, Selmer/descent, and
  height arguments are explicit proof obligations in the manuscript.
- `(H)` is the effective height input used for high-genus components and for the number-field
  classification theorem.
- `(S)` is the statement that, for every elliptic curve, some rational prime has finite primary
  Tate--Shafarevich part. The algorithm searches for the prime; it is not supplied as a hidden
  parameter.
- The finitely generated subring theorem uses the effective `S`-unit and finite-residue
  procedures in addition to `(H)` and does not call the number-field rank oracle on its genus-one
  branch.
- The Lean project formalizes the final assembly once these data are supplied. It does not claim
  that every arrow above is an already implemented executable algorithm in Mathlib.
