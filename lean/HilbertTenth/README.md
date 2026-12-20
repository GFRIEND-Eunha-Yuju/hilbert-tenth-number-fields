# HilbertTenth Lean modules

The modules in this directory formalize the semantic contracts and the conditional assembly
of the number-field paper. `Foundations.lean` makes the external inputs visible as data
(`HeightOracle`, `ShaPrimaryStability`, and the geometry/reduction fields) instead of hiding
them in custom axioms. The imported `Plane/` library is the separately audited rational
plane-curve component; it is not silently counted as a proof of the arbitrary-number-field
claims.
