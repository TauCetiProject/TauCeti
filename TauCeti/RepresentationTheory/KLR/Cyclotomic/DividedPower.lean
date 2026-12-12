/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation
public import TauCeti.RepresentationTheory.KLR.DividedPower

/-!
# Divided powers on the final strands of a cyclotomic quotient

Fix a colour `c` and strand counts `n` and `m`. In the cyclotomic quotient `R^Λₙ₊ₘ`, place the
quiver Hecke algebra `Rₘ` on the last `m` strands. The images of `e(cᵐ)` and of the
divided-power idempotent `e(c^(m))` are the idempotents `e(n, cᵐ) = ι(1 ⊗ e(cᵐ))` and
`e(n, c^(m)) = ι(1 ⊗ e(c^(m)))`, the sums of `e(i cᵐ)` and of `e(i) ⊗ e(c^(m))` over all colour
sequences `i` of the first `n` strands.

Cutting a module `M` over `R^Λₙ₊ₘ` by `e(n, cᵐ)` keeps the part of `M` on which the last `m`
strands carry colour `c`, the module underlying `m` successive restrictions along `c`; cutting by
`e(n, c^(m))` gives the module underlying divided-power restriction. The decomposition of `e(cᵐ)`
into `m!` orthogonal idempotents equivalent to `e(c^(m))` transports to `R^Λₙ₊ₘ`, so:

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_linearEquiv_pi_smul_top_dividedPowerIdempotent`:
  `e(n, cᵐ)M ≅ (e(n, c^(m))M)^(m!)`, compatibly with the action of `R^Λₙ` on the first `n`
  strands;
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_linearEquiv_pi_span_dividedPowerIdempotent`:
  `R^Λₙ₊ₘ e(n, cᵐ) ≅ (R^Λₙ₊ₘ e(n, c^(m)))^(m!)` as left `R^Λₙ₊ₘ`-modules, compatibly with right
  multiplication by `R^Λₙ`. These are the bimodules defining `m`-fold induction along `c` and
  divided-power induction.

These are the module-level content of the ungraded decompositions `Eᵢᵐ ≅ (Eᵢ^(m))^(⊕m!)` and
`Fᵢᵐ ≅ (Fᵢ^(m))^(⊕m!)` of the divided-power functors between cyclotomic quotients; the functors
themselves, their grading shifts and the passage to fixed content are not constructed here. The
statements hold over every commutative ring, for all parameters and every weight `Λ`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the divided-power functors.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the divided-power idempotents.
-/

public section

noncomputable section

open scoped Pointwise TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n m : ℕ) (c : I)

/-- The quiver Hecke algebra `Rₘ` on the last `m` strands of the cyclotomic quotient `R^Λₙ₊ₘ`:
the restriction `z ↦ ι(1 ⊗ z)` of cyclotomic concatenation to its right factor. -/
def finalBlockMap : QuiverHeckeAlgebra P m →ₐ[k] CyclotomicQuiverHeckeAlgebra P (n + m) Λ :=
  mkAlgHom.comp (blockMap P n m (n + m) le_rfl)

@[simp]
theorem finalBlockMap_apply (z : QuiverHeckeAlgebra P m) :
    finalBlockMap P Λ n m z = mkAlgHom (blockMap P n m (n + m) le_rfl z) :=
  (rfl)

/-- The final-block map is cyclotomic concatenation with `1` on the first `n` strands. -/
theorem concat_one_tmul (z : QuiverHeckeAlgebra P m) :
    concat P Λ n m (1 ⊗ₜ[k] z) = finalBlockMap P Λ n m z := by
  rw [concat_tmul, map_one, one_mul, finalBlockMap_apply]

/-- The first `n` strands commute with the last `m` strands. -/
theorem commute_initialBlockMap_finalBlockMap (z : CyclotomicQuiverHeckeAlgebra P n Λ)
    (w : QuiverHeckeAlgebra P m) :
    Commute (initialBlockMap P Λ n (n + m) (by omega) z) (finalBlockMap P Λ n m w) := by
  rw [finalBlockMap_apply]
  exact commute_initialBlockMap_mkAlgHom_blockMap _ _ le_rfl z w

/-- **`e(n, cᵐ)M ≅ (e(n, c^(m))M)^(m!)`.** For every module `M` over the cyclotomic quotient
`R^Λₙ₊ₘ`, the piece of `M` cut out by `e(n, cᵐ)`, the image of `e(cᵐ)` on the last `m` strands,
is isomorphic as a `k`-module to `m!` copies of the piece cut out by `e(n, c^(m))`, the image of
the divided-power idempotent, indexed by the Artin exponents. The isomorphism commutes with the
action of `R^Λₙ` on the first `n` strands. -/
theorem exists_linearEquiv_pi_smul_top_dividedPowerIdempotent (M : Type*) [AddCommMonoid M]
    [Module (CyclotomicQuiverHeckeAlgebra P (n + m) Λ) M] [Module k M]
    [IsScalarTower k (CyclotomicQuiverHeckeAlgebra P (n + m) Λ) M] :
    ∃ Φ : ↥(finalBlockMap P Λ n m (e fun _ => c) • (⊤ : Submodule k M)) ≃ₗ[k]
        (ArtinExponent m → ↥(finalBlockMap P Λ n m
          (QuiverHeckeAlgebra.dividedPowerIdempotent P m c) • (⊤ : Submodule k M))),
      ∀ (z : CyclotomicQuiverHeckeAlgebra P n Λ)
        (x : ↥(finalBlockMap P Λ n m (e fun _ => c) • (⊤ : Submodule k M)))
        (hx : initialBlockMap P Λ n (n + m) (by omega) z • (x : M) ∈
          finalBlockMap P Λ n m (e fun _ => c) • (⊤ : Submodule k M))
        (a : ArtinExponent m),
        (Φ ⟨initialBlockMap P Λ n (n + m) (by omega) z • (x : M), hx⟩ a : M) =
          initialBlockMap P Λ n (n + m) (by omega) z • (Φ x a : M) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_pi_smul_top_map_dividedPowerIdempotent P m c
    (finalBlockMap P Λ n m) (S := k) (M := M)
  exact ⟨Φ, fun z => hΦ _ (commute_initialBlockMap_finalBlockMap P Λ n m z)⟩

/-- **`R^Λₙ₊ₘ e(n, cᵐ) ≅ (R^Λₙ₊ₘ e(n, c^(m)))^(m!)`.** In the cyclotomic quotient `R^Λₙ₊ₘ`, the
left ideal generated by `e(n, cᵐ)`, the image of `e(cᵐ)` on the last `m` strands, is a direct
sum of `m!` copies of the left ideal generated by `e(n, c^(m))`, the image of the divided-power
idempotent, indexed by the Artin exponents. The isomorphism of left `R^Λₙ₊ₘ`-modules commutes
with right multiplication by `R^Λₙ` on the first `n` strands. -/
theorem exists_linearEquiv_pi_span_dividedPowerIdempotent :
    ∃ Φ : Ideal.span {(finalBlockMap P Λ n m (e fun _ => c))} ≃ₗ[
        CyclotomicQuiverHeckeAlgebra P (n + m) Λ] (ArtinExponent m →
          Ideal.span {(finalBlockMap P Λ n m (QuiverHeckeAlgebra.dividedPowerIdempotent P m c))}),
      ∀ (z : CyclotomicQuiverHeckeAlgebra P n Λ)
        (x : Ideal.span {(finalBlockMap P Λ n m (e fun _ => c))})
        (hx : x.val * initialBlockMap P Λ n (n + m) (by omega) z ∈
          Ideal.span {(finalBlockMap P Λ n m (e fun _ => c))})
        (a : ArtinExponent m),
        (Φ ⟨x.val * initialBlockMap P Λ n (n + m) (by omega) z, hx⟩ a).val =
          (Φ x a).val * initialBlockMap P Λ n (n + m) (by omega) z := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_pi_span_map_dividedPowerIdempotent P m c
    (finalBlockMap P Λ n m)
  exact ⟨Φ, fun z => hΦ _ (commute_initialBlockMap_finalBlockMap P Λ n m z)⟩

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
