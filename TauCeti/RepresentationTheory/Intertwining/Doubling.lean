/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Indecomposable
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Wiese's doubled-representation criterion

Suppose that a rank-two representation over a local ring occurs twice in the middle
of a short exact sequence and that the rank-two quotient is residually indecomposable.
Then both the kernel and the quotient are equivalent to the original representation.
In particular, triviality of the inertia action on the quotient implies triviality on
the original representation by `Representation.Equiv.ker_eq`. This is the doubling
argument for weight one when residual Frobenius has a repeated root and is nonscalar.

The residual representation is `Representation.baseChange` to the residue field.
Indecomposability refers to its module over the monoid algebra. No equivariant
splitting is assumed.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), Lemma 3.17, p. 333 (indecomposable residual quotient).
* G. Wiese, *On Galois representations of weight one*, Doc. Math. 19 (2014),
  Proposition 4.4 (the variant with indecomposable residual kernel).
-/

public section

open Function Module IsLocalRing
open scoped TensorProduct MonoidAlgebra

namespace Representation.IntertwiningMap

variable {R G M N L : Type*} [CommRing R] [IsLocalRing R] [Monoid G]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
  {ρ : Representation R G M} {σ : Representation R G N} {τ : Representation R G L}

local notation "κ" => ResidueField R

/-- If a finite representation needs at most two generators over the local coefficient
ring and its reduction is indecomposable, any surjection from a pair of representations
is already surjective on one of the two summands. -/
theorem surjective_comp_inl_or_surjective_comp_inr_of_isIndecomposableModule_asModule_baseChange
    [Module.Finite R L] (q : IntertwiningMap (ρ.prod σ) τ) (hq : Surjective q)
    (hd : finrank κ (κ ⊗[R] L) ≤ 2)
    (hind : TauCeti.IsIndecomposableModule κ[G] (τ.baseChange κ).asModule) :
    Surjective (q.comp (inl R ρ σ)) ∨ Surjective (q.comp (inr R ρ σ)) := by
  let f := q.comp (inl R ρ σ)
  let g := q.comp (inr R ρ σ)
  have hsum : f.toLinearMap.coprod g.toLinearMap = q.toLinearMap :=
    LinearMap.coprod_comp_inl_inr q.toLinearMap
  have htop : (f.baseChange κ).range ⊔ (g.baseChange κ).range = ⊤ := by
    rw [← Subrepresentation.toSubmodule_inj, Subrepresentation.toSubmodule_sup,
      Subrepresentation.toSubmodule_top]
    simp only [range_toSubmodule, toLinearMap_baseChange, LinearMap.range_baseChange]
    rw [← Submodule.baseChange_sup, ← LinearMap.range_coprod, hsum,
      LinearMap.range_eq_top.mpr hq, Submodule.baseChange_top]
  have h := Subrepresentation.eq_top_or_eq_top_of_sup_eq_top_of_isIndecomposableModule_asModule
    _ _ htop hd hind
  -- Nakayama applied to the cokernel of the surviving coordinate.
  simp only [← surjective_iff_range_eq_top, coe_baseChange, ← LinearMap.range_eq_top,
    LinearMap.range_baseChange, Submodule.baseChange_eq_top_iff_subsingleton,
    IsLocalRing.subsingleton_tensorProduct, Submodule.Quotient.subsingleton_iff] at h
  exact h.imp LinearMap.range_eq_top.mp LinearMap.range_eq_top.mp

/-- **Wiese's doubled-representation criterion** (Calegari–Geraghty, Lemma 3.17).
In an exact sequence `0 → σ → ρ × ρ → τ → 0` with `ρ` and `τ` free of rank two and
the reduction of `τ` indecomposable, both outer terms are equivalent to `ρ`. -/
theorem nonempty_equiv_of_exact_double [Module.Free R M] [Module.Free R L]
    (i : IntertwiningMap σ (ρ.prod ρ)) (q : IntertwiningMap (ρ.prod ρ) τ)
    (hi : Injective i) (hex : Exact i q) (hq : Surjective q)
    (hm : finrank R M = 2) (hl : finrank R L = 2)
    (hind : TauCeti.IsIndecomposableModule κ[G] (τ.baseChange κ).asModule) :
    Nonempty (σ.Equiv ρ) ∧ Nonempty (ρ.Equiv τ) := by
  have := Module.finite_of_finrank_eq_succ hm
  have := Module.finite_of_finrank_eq_succ hl
  have hd : finrank κ (κ ⊗[R] L) ≤ 2 := by rw [finrank_baseChange, hl]
  have lift (u : IntertwiningMap ρ (ρ.prod ρ)) (p : IntertwiningMap (ρ.prod ρ) ρ)
      (hu : Surjective (q.comp u)) (hp : Surjective p)
      (hup : Exact u p) : Nonempty (σ.Equiv ρ) ∧ Nonempty (ρ.Equiv τ) := by
    have hb : Bijective (q.comp u) :=
      OrzechProperty.bijective_of_surjective_of_finrank_le (q.comp u).toLinearMap hu
        (hm.trans hl.symm).le
    have he : Exact i.toLinearMap q.toLinearMap := hex
    have he' : Exact u.toLinearMap p.toLinearMap := hup
    -- The chosen summand complements the kernel, so the opposite projection
    -- restricts to an equivalence on that kernel.
    have hb' : Bijective (q.toLinearMap ∘ₗ u.toLinearMap) := hb
    have hv : Bijective (p.toLinearMap ∘ₗ i.toLinearMap) := by
      refine LinearMap.bijective_comp_iff.mpr ⟨hi, ?_, hp⟩
      rw [← he.linearMap_ker_eq, he'.linearMap_ker_eq]
      exact (LinearMap.bijective_comp_iff.mp hb').2.1.symm
    exact ⟨⟨(p.comp i).ofBijective hv⟩, ⟨(q.comp u).ofBijective hb⟩⟩
  rcases q.surjective_comp_inl_or_surjective_comp_inr_of_isIndecomposableModule_asModule_baseChange
      hq hd hind with h | h
  · exact lift (inl R ρ ρ) (snd R ρ ρ) h (snd_surjective ρ ρ) Exact.inl_snd
  · exact lift (inr R ρ ρ) (fst R ρ ρ) h (fst_surjective ρ ρ) Exact.inr_fst

end Representation.IntertwiningMap
