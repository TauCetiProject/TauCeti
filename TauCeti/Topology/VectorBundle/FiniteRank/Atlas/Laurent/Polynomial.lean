/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.Basic
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.Approximation

/-!
# Polynomial clutching functions

Let `E` be a complex bundle over a space `X`. A polynomial `p = ∑ₖ pₖ Tᵏ` over the ring of
endomorphisms of `E` has a value `p(z) = ∑ₖ zᵏ pₖ` at the coordinate `z` of the circle, an
endomorphism of the pullback of `E` to `X × S¹`. This is the ring homomorphism
`TauCeti.FiniteRankAtlas.polynomialEnd`. Its values are the Laurent polynomials without negative
powers of `z` (`TauCeti.FiniteRankAtlas.asHom_polynomialEnd`).

Negative powers can be cleared: every Laurent polynomial is `z⁻ᵐ p(z)` for a polynomial `p` and a
natural number `m` (`TauCeti.FiniteRankAtlas.exists_laurentHom_eq_circlePow_smul_polynomialEnd`).
Over a compact space, every automorphism of the pullback of `E` to `X × S¹` is therefore homotopic,
through automorphisms, to one of the form `z⁻ᵐ p(z)`
(`TauCeti.FiniteRankAtlas.exists_polynomialEnd_finiteRankAtlasHomotopic`).

## Implementation notes

As in `TauCeti/Topology/VectorBundle/FiniteRank/Atlas/Laurent/Basic.lean`, the fibre over `(x, z)`
of the pullback of `E` to `X × S¹` is that of `E` over `x`, and iterated pullbacks are pullbacks
along composites, literally but only after unfolding `pullback`. Where proofs below use this, lemmas
are applied by unification, as terms, rather than by `rw`.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math.
  112 (1964), 229–247.
* A. Hatcher, *Vector Bundles and K-Theory*, §2.1.
-/

public section

open Bundle CategoryTheory Polynomial

namespace TauCeti.FiniteRankAtlas

universe u w

variable {X : Type u} [TopologicalSpace X] {E : FiniteRankAtlas ℂ X}

variable (E) in
/-- The value `p(z) = ∑ₖ zᵏ pₖ`, at the coordinate `z` of the circle, of a polynomial `p` whose
coefficients are endomorphisms of a bundle `E` over `X`. It is an endomorphism of the pullback of
`E` to `X × S¹`. -/
noncomputable def polynomialEnd :
    (End E)[X] →+* End (E.pullback (ContinuousMap.fst : C(X × Circle, X))) :=
  eval₂RingHom' (pullbackEnd E .fst)
    (.of (circlePow X 1 • 𝟙 _)) fun f ↦ End.ext (by simp)

/-- The value at `z` as the evaluation of the polynomial with pulled-back coefficients. -/
theorem polynomialEnd_eq_eval (p : (End E)[X]) :
    polynomialEnd E p =
      (p.map (pullbackEnd E .fst)).eval (.of (circlePow X 1 • 𝟙 _)) :=
  (eval_map _ _).symm

@[simp] theorem asHom_polynomialEnd_monomial (k : ℕ) (f : End E) :
    (polynomialEnd E (monomial k f)).asHom = circlePow X k • pullbackMap .fst f.asHom := by
  let P := E.pullback (ContinuousMap.fst : C(X × Circle, X))
  have hz (k : ℕ) : (End.of (circlePow X 1 • 𝟙 P) ^ k).asHom = circlePow X k • 𝟙 P := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, ih, smul_smul, circlePow_add]
  rw [polynomialEnd_eq_eval, map_monomial, eval_monomial, End.mul_asHom, hz, asHom_pullbackEnd,
    Linear.smul_comp, Category.id_comp]

@[simp] theorem asHom_polynomialEnd_C (f : End E) :
    (polynomialEnd E (C f)).asHom = pullbackMap .fst f.asHom := by
  simpa using asHom_polynomialEnd_monomial 0 f

@[simp] theorem asHom_polynomialEnd_X :
    (polynomialEnd E Polynomial.X).asHom = circlePow X 1 • 𝟙 (E.pullback .fst) := by
  rw [← monomial_one_one_eq_X, asHom_polynomialEnd_monomial, End.one_asHom, pullbackMap_id,
    Nat.cast_one]

/-- The value of a polynomial at `z` is the Laurent polynomial with the same coefficients. -/
theorem asHom_polynomialEnd (p : (End E)[X]) :
    (polynomialEnd E p).asHom = laurentHom (p.sum fun k f ↦ .single (k : ℤ) f.asHom) := by
  conv_lhs => rw [p.as_sum_support, map_sum, End.sum_asHom]
  simp only [Polynomial.sum, map_sum, laurentHom_single, asHom_polynomialEnd_monomial]

/-- The fibre map of `p(z)` over `(x, z)` is the value at `z` of the polynomial with coefficients
the fibre maps over `x`. -/
@[simp] theorem fiberMap_asHom_polynomialEnd (p : (End E)[X]) (x : X) (z : Circle) :
    (polynomialEnd E p).asHom.fiberMap (x, z) =
      p.sum fun k f ↦ (z : ℂ) ^ k • f.asHom.fiberMap x := by
  conv_lhs => rw [p.as_sum_support, map_sum, End.sum_asHom, fiberMap_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [asHom_polynomialEnd_monomial, fiberMap_smul]
  exact congrArg₂ (· • ·) (by simp) (fiberMap_pullbackMap .fst _ (x, z))

/-- Taking values at `z` commutes with pullback along `h : X' → X`. -/
@[simp] theorem pullbackMap_asHom_polynomialEnd {X' : Type w} [TopologicalSpace X'] (h : C(X', X))
    (p : (End E)[X]) :
    pullbackMap (h.prodMap (.id Circle)) (polynomialEnd E p).asHom =
      (polynomialEnd (E.pullback h) (p.map (pullbackEnd E h))).asHom := by
  -- Both sides are maps between the pullbacks of `E` along `(x', z) ↦ h x'`, which agree literally
  -- by `pullback_comp`.
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, End.add_asHom, End.add_asHom, ← hp, ← hq]
    exact pullbackMap_add _ _ _
  | monomial k f =>
    rw [Polynomial.map_monomial, asHom_polynomialEnd_monomial, asHom_polynomialEnd_monomial,
      asHom_pullbackEnd]
    simpa using pullbackMap_laurentHom h (.single k f.asHom)

/-- **Clearing negative powers.** Every Laurent polynomial with coefficients endomorphisms of `E` is
`z⁻ᵐ p(z)` for a natural number `m` and a polynomial `p`. -/
theorem exists_laurentHom_eq_circlePow_smul_polynomialEnd (a : ℤ →₀ (E ⟶ E)) :
    ∃ (m : ℕ) (p : (End E)[X]), laurentHom a = circlePow X (-m) • (polynomialEnd E p).asHom := by
  let m := a.support.sup Int.natAbs
  have hm {k : ℤ} (hk : k ∈ a.support) : ((k + m).toNat : ℤ) = k + m :=
    Int.toNat_of_nonneg (by have : k.natAbs ≤ m := Finset.le_sup hk; omega)
  refine ⟨m, ∑ k ∈ a.support, monomial (k + m).toNat (.of (a k)), ?_⟩
  rw [map_sum, End.sum_asHom, Finset.smul_sum, laurentHom_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [asHom_polynomialEnd_monomial, hm hk, smul_smul, ← circlePow_add, add_comm k,
    neg_add_cancel_left]

/-- **Clutching functions are homotopic to `z⁻ᵐ p(z)`.** Let `E` be a complex bundle over a compact
space `X`. Every automorphism `φ` of the pullback of `E` to `X × S¹` is homotopic through
automorphisms to `z⁻ᵐ p(z)` for a natural number `m` and a polynomial `p` whose coefficients are
endomorphisms of `E` and whose value at `z` is an automorphism. -/
theorem exists_polynomialEnd_finiteRankAtlasHomotopic [CompactSpace X]
    (φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback ContinuousMap.fst) :
    ∃ (m : ℕ) (p : (End E)[X])
      (ψ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback ContinuousMap.fst),
      ψ.hom = (polynomialEnd E p).asHom ∧
        φ.FiniteRankAtlasHomotopic (ψ ≪≫ circlePowIso _ (-m)) := by
  obtain ⟨a, -, σ, hσ, h⟩ := exists_laurentHom_finiteRankAtlasHomotopic φ 0 (Y := ∅) (by simp)
  obtain ⟨m, p, hp⟩ := exists_laurentHom_eq_circlePow_smul_polynomialEnd a
  refine ⟨m, p, σ ≪≫ circlePowIso _ m, ?_, ?_⟩
  · simp [hσ, hp, smul_smul, ← circlePow_add]
  · rwa [Iso.trans_assoc, circlePowIso_trans, add_neg_cancel, circlePowIso_zero, Iso.trans_refl]

end TauCeti.FiniteRankAtlas
