/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RepresentationTheory.Invariants
import TauCeti.Algebra.Polynomial.Module.Basic
import TauCeti.FieldTheory.FG
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicIndependent
import TauCeti.FieldTheory.IntermediateField.Adjoin.RestrictScalars
import TauCeti.FieldTheory.IntermediateField.Adjoin.SubmoduleRelation
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.IsAlgClosed.Embedding
import TauCeti.LinearAlgebra.LinearMap.FixedPoints
import TauCeti.RepresentationTheory.GaloisDescent.FiniteIndex
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.OfAlgEquiv
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Semilinear descent from a finitely generated extension

Let `E` be a field of characteristic zero and `Ω` an algebraically closed extension of `E` of
infinite transcendence degree, for instance `ℂ` over a number field. Let `ρ` be a semilinear
representation of `Gal(Ω/E)`, the group of all automorphisms of `Ω` over `E`, on an `Ω`-vector space
`V`. If there is a finitely generated extension `L / E` in `Ω` such that the vectors fixed by the
automorphisms over `L` span `V`, then already the vectors fixed by all of `Gal(Ω/E)` span `V`, and
`Ω ⊗[E] V^Gal(Ω/E) → V` is bijective. So a semilinear system which is split over some finitely
generated extension of `E` is split over `E`. There is no dimension restriction on `V`. Likewise, if
`Gal(Ω/E)` acts semilinearly on an `Ω`-algebra by ring automorphisms, and the elements fixed by the
automorphisms over some finitely generated extension of `E` span the algebra, then the elements
fixed by all of `Gal(Ω/E)` are an `E`-form of it.

The extension `L` has to be the same for all vectors, and `Ω / E` must have infinite transcendence
degree. The Kähler differentials of `Ω / E` are spanned by the differentials `dt`, and `dt` is fixed
by the automorphisms over `E(t)`, but no nonzero differential is invariant under all automorphisms.
If `Ω / E` has transcendence degree one and `t` is transcendental, this space is `Ω dt`, and the
single field `L = E(t)` works for all vectors.

## Main results

* `TauCeti.GaloisDescent.span_invariants_eq_top_of_fg`: if the vectors fixed by the automorphisms
  over a finitely generated `L / E` span `V`, so do the invariant vectors.
* `TauCeti.GaloisDescent.span_invariants_eq_top_iff_exists_fg`: this characterizes the semilinear
  representations spanned by their invariant vectors.
* `TauCeti.GaloisDescent.liftBaseChange_invariants_bijective_of_fg`: then `V` is the scalar
  extension of its space of invariant vectors.
* `MonoidHom.isBaseChange_fixedSubalgebra_of_fg`: the version for algebras, under the same
  hypothesis.

## Proof

Adjoin the generators of `L` one at a time, so that it suffices to pass from `K(x)` to `K`. If `x`
is algebraic over `K`, the automorphisms over `K(x)` have finite index in those over `K`, and this
is `TauCeti.GaloisDescent.mem_span_invariants_of_finiteIndex`.

Let `x = t` be transcendental over `K`. Choose a basis `b` of `V` of vectors fixed over `K(t)`, let
`w` be fixed over `K(t)`, take `s` transcendental over `K(t)` and an automorphism `σ` over `K` with
`σ t = s`. The vector `σ w` is fixed over `K(s)`, so its coordinates lie in `K(t, s)`, and clearing
denominators gives `d(s) • σ w = U(s)`, where `d` is a polynomial over `K(t)` and `U` is a
polynomial whose coefficients are vectors fixed over `K(t)`. An automorphism over `K(s)`
which moves `t` to an independent element fixes `σ w`, so it relates `d` and `U` to their conjugates
by an identity at `s`. As `s` is transcendental this is an identity of polynomials, and at a point
`c` of `K` with `d(c) ≠ 0` it says that `d(c)⁻¹ • U(c)` is fixed over `K`. Finally, `U(s)` lies in
the span of the values of `U` at infinitely many points of `K`.

## References

* J. S. Milne, *Descent for Shimura varieties*, Michigan Math. J. 46 (1999), 203–208, Theorem 1.1
  and Corollary 1.2, for the corresponding statement on quasi-projective varieties.
* A. Weil, *The field of definition of a variety*, Amer. J. Math. 78 (1956), 509–524.
-/

public section

open IntermediateField Cardinal Polynomial

namespace TauCeti.GaloisDescent

variable {E Ω V : Type*} [Field E] [Field Ω] [Algebra E Ω]
  [AddCommGroup V] [Module E V] [Module Ω V] {ρ : Representation E Gal(Ω/E) V}

/-- The vectors fixed by the automorphisms of `Ω` over `K`. -/
private noncomputable abbrev fixedBy (ρ : Representation E Gal(Ω/E) V) (K : IntermediateField E Ω) :
    Submodule E V :=
  Representation.invariants (ρ.comp K.fixingSubgroup.subtype)

omit [Module Ω V] in
private theorem mem_fixedBy {K : IntermediateField E Ω} {v : V} :
    v ∈ fixedBy ρ K ↔ ∀ g ∈ K.fixingSubgroup, ρ g v = v := by
  simp [fixedBy, Representation.mem_invariants]

/-- The operator `ρ g`, as a map semilinear along `g`. -/
private def semilinearEnd (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    (g : Gal(Ω/E)) : V →ₛₗ[(g : Ω →+* Ω)] V :=
  { ρ g with map_smul' := hsemi g }

private theorem semilinearEnd_apply
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v) (g : Gal(Ω/E)) (v : V) :
    semilinearEnd hsemi g v = ρ g v := rfl

/-- The span of the vectors fixed over `K` is stable under the automorphisms over `K`. -/
private theorem apply_mem_span_fixedBy
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} {g : Gal(Ω/E)} (hg : g ∈ K.fixingSubgroup) {v : V}
    (hv : v ∈ Submodule.span Ω (fixedBy ρ K : Set V)) :
    ρ g v ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
  refine Submodule.mapsTo_span (f := semilinearEnd hsemi g) (fun w hw ↦ ?_) hv
  rwa [semilinearEnd_apply, mem_fixedBy.mp hw g hg]

/-- In a basis of vectors fixed over `K`, a vector fixed over `K` has coordinates in `K`. -/
private theorem repr_mem [IsAlgClosed Ω] [CharZero E]
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} {ι : Type*} (b : Module.Basis ι Ω V)
    (hb : ∀ i, b i ∈ fixedBy ρ K) {v : V} (hv : v ∈ fixedBy ρ K) (i : ι) : b.repr v i ∈ K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨a, ha⟩ := (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := K) (b.repr v i)).2
    fun τ ↦ by
      have hτ := K.restrictScalars_mem_fixingSubgroup τ
      have hF {x : V} (hx : x ∈ fixedBy ρ K) :
          Function.IsFixedPt (semilinearEnd hsemi (τ.restrictScalars E)) x :=
        (semilinearEnd_apply hsemi _ x).trans (mem_fixedBy.mp hx _ hτ)
      simpa [Function.IsFixedPt] using
        (b.isFixedPt_iff_forall_repr fun j ↦ hF (hb j)).mp (hF hv) i
  exact ha ▸ a.property

/-- The field `K(t)`, as an intermediate field of `Ω / E`. -/
private abbrev adj (K : IntermediateField E Ω) (t : Ω) : IntermediateField E Ω :=
  K⟮t⟯.restrictScalars E

/-- `Transcendental.adjoin_simple` for the fields `adj K t` and `adj K s`. -/
private theorem transcendental_adj_exchange {K : IntermediateField E Ω} {s t : Ω}
    (ht : Transcendental K t) (hs : Transcendental (adj K t) s) : Transcendental (adj K s) t :=
  -- `K⟮t⟯.restrictScalars E` has the elements of `K⟮t⟯` and the same action on `Ω`, by definition.
  ht.adjoin_simple hs

/-- Let `d` be a polynomial and `U` a polynomial with coefficients in `V`, both with coefficients
fixed over `K(t)`, and `y` a vector with `d(s) • y = U(s)`. Let `τ` be an automorphism over `K`
fixing `s` and `y`, such that `s` is transcendental over `K(t, τ t)`. Then `τ` fixes
`d(c)⁻¹ • U(c)` for `c ∈ K`. -/
private theorem apply_eq_of_moves [IsAlgClosed Ω] [CharZero E]
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} {s t c : Ω} {τ : Gal(Ω/E)} (hτ : τ ∈ K.fixingSubgroup)
    (hτs : τ s = s) (hs : Transcendental (adj (adj K t) (τ t)) s)
    {d : Ω[X]} {U : PolynomialModule Ω V} {y : V}
    (hd : ∀ g ∈ (adj K t).fixingSubgroup, ∀ x, g (d.eval x) = d.eval (g x))
    (hU : ∀ g ∈ (adj K t).fixingSubgroup, ∀ x,
      ρ g (PolynomialModule.eval x U) = PolynomialModule.eval (g x) U)
    (hy : ρ τ y = y) (hsy : d.eval s • y = PolynomialModule.eval s U) (hc : c ∈ K)
    (hdc : d.eval c ≠ 0) :
    ρ τ ((d.eval c)⁻¹ • PolynomialModule.eval c U) = (d.eval c)⁻¹ • PolynomialModule.eval c U := by
  -- The conjugate `x ↦ ρ τ (U (τ⁻¹ x))` of `U` is a polynomial with coefficients in `V`.
  let f := semilinearEnd hsemi τ
  let U' : PolynomialModule Ω V := .ofCoeff Ω (U.coeff.mapRange f (map_zero f))
  have hU' (x : Ω) : PolynomialModule.eval x U' = ρ τ (PolynomialModule.eval (τ⁻¹ x) U) := by
    simpa [f, semilinearEnd_apply] using PolynomialModule.eval_ofCoeff_mapRange f U (τ⁻¹ x)
  -- Clearing denominators, the claim at `c` reads `Φ(c) = 0`. By `d(s) • y = U(s)`, `Φ(s) = 0`.
  let Φ : PolynomialModule Ω V := (τ • d) • U - d • U'
  have hΦ (x : Ω) : PolynomialModule.eval x Φ = τ (d.eval (τ⁻¹ x)) • PolynomialModule.eval x U -
      d.eval x • ρ τ (PolynomialModule.eval (τ⁻¹ x) U) := by
    simp [Φ, hU', smul_eval, AlgEquiv.smul_def]
  have hinv (z : Ω) (hz : τ z = z) : τ⁻¹ z = z := by
    simpa using (congrArg (τ⁻¹ : Gal(Ω/E)) hz).symm
  have hΦs : PolynomialModule.eval s Φ = 0 := by
    rw [hΦ, hinv s hτs, ← hsy, hsemi, hy, smul_comm, sub_self]
  have hΦg (g) (hg : g ∈ (adj (adj K t) (τ t)).fixingSubgroup) (x : Ω) :
      ρ g (PolynomialModule.eval x Φ) = PolynomialModule.eval (g x) Φ := by
    obtain ⟨hg', hgr⟩ := mem_fixingSubgroup_restrictScalars_adjoin_simple.1 hg
    have hconj := inv_mul_mul_mem_fixingSubgroup_restrictScalars_adjoin_simple hτ <|
      mem_fixingSubgroup_restrictScalars_adjoin_simple.2
        ⟨(mem_fixingSubgroup_restrictScalars_adjoin_simple.1 hg').1, hgr⟩
    have h1 : g * τ = τ * (τ⁻¹ * g * τ) := by group
    have h2 (z : Ω) : (τ⁻¹ * g * τ) (τ⁻¹ z) = τ⁻¹ (g z) := by simp
    have h3 (z : Ω) : g (τ z) = τ ((τ⁻¹ * g * τ) z) := by simp
    have h4 (v : V) : ρ g (ρ τ v) = ρ τ (ρ (τ⁻¹ * g * τ) v) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, h1]
    simp only [hΦ, map_sub, hsemi, hU g hg', hd g hg']
    rw [h3, h4, hd _ hconj, hU _ hconj, h2]
  -- As `Φ` is equivariant over `K(t, τ t)`, it vanishes at the infinitely many conjugates of `s`.
  have hΦc : PolynomialModule.eval c Φ = 0 := by
    have : CharZero (adj (adj K t) (τ t)) :=
      charZero_of_injective_algebraMap (algebraMap E _).injective
    refine (Submodule.mem_bot Ω).1 <| PolynomialModule.eval_mem_of_infinite
      (S := MulAction.orbit (adj (adj K t) (τ t)).fixingSubgroup s) (fun hfin ↦ hs ?_) ?_ c
    · have h := isIntegral_fixedField_of_finite_orbit hfin
      rw [fixedField_fixingSubgroup] at h
      exact h.isAlgebraic
    · rintro _ ⟨g, rfl⟩
      simp [Subgroup.smul_def, AlgEquiv.smul_def, ← hΦg g g.property, hΦs]
  have hτc : τ c = c := (K.mem_fixingSubgroup_iff τ).1 hτ c hc
  have hτd : τ (d.eval c) ≠ 0 := by simpa using hdc
  rw [hΦ, hinv c hτc, sub_eq_zero] at hΦc
  rw [hsemi, map_inv₀, inv_smul_eq_iff₀ hτd, smul_comm, hΦc,
    inv_smul_smul₀ hdc]

/-- Let `d` be a polynomial and `U` a polynomial with coefficients in `V`, both with coefficients
fixed over `K(t)`, and `y` a vector fixed over `K(s)` with `d(s) • y = U(s)`, where `t` and `s` are
independent over `K`. Then `d(c)⁻¹ • U(c)` is fixed over `K` for `c ∈ K`. -/
private theorem specialize_mem_fixedBy [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} (hK : K.FG) {s t c : Ω} (ht : Transcendental K t)
    (hs : Transcendental (adj K t) s)
    {d : Ω[X]} {U : PolynomialModule Ω V} {y : V}
    (hd : ∀ g ∈ (adj K t).fixingSubgroup, ∀ x, g (d.eval x) = d.eval (g x))
    (hU : ∀ g ∈ (adj K t).fixingSubgroup, ∀ x,
      ρ g (PolynomialModule.eval x U) = PolynomialModule.eval (g x) U)
    (hy : y ∈ fixedBy ρ (adj K s)) (hsy : d.eval s • y = PolynomialModule.eval s U) (hc : c ∈ K)
    (hdc : d.eval c ≠ 0) :
    (d.eval c)⁻¹ • PolynomialModule.eval c U ∈ fixedBy ρ K := by
  set e := (d.eval c)⁻¹ • PolynomialModule.eval c U
  have he : e ∈ fixedBy ρ (adj K t) := mem_fixedBy.2 fun g hg ↦ by
    have hgc : g c = c := (K.mem_fixingSubgroup_iff g).1
      (mem_fixingSubgroup_restrictScalars_adjoin_simple.1 hg).1 c hc
    simp only [e, hsemi, map_inv₀, hd g hg, hU g hg, hgc]
  refine mem_fixedBy.2 fun τ hτ ↦ ?_
  have hfin (x : Ω) : ({x} : Set Ω).Finite := Set.finite_singleton x
  obtain ⟨r, hr⟩ := exists_transcendental_of_trdeg_lt
    ((((hK.restrictScalars_adjoin (hfin t)).restrictScalars_adjoin
      (hfin s)).restrictScalars_adjoin (hfin (τ t))).trdeg_lt_aleph0.trans_le hΩ)
  have hle (K' : IntermediateField E Ω) (x : Ω) : K' ≤ adj K' x := le_of_isScalarTower
  have hrts : Transcendental (adj (adj K t) s) r := hr.of_tower_top_of_subalgebra_le (hle _ _)
  have hrt : Transcendental (adj K t) r := hrts.of_tower_top_of_subalgebra_le (hle _ _)
  have hrs : Transcendental (adj K s) r := hrts.of_tower_top_of_subalgebra_le <|
    TauCeti.IntermediateField.restrictScalars_adjoin_le_of_le (hle K t) {s}
  have hrτ : Transcendental (adj K (τ t)) r := hr.of_tower_top_of_subalgebra_le <|
    TauCeti.IntermediateField.restrictScalars_adjoin_le_of_le ((hle K t).trans (hle _ s)) {τ t}
  have hτt : Transcendental K (τ t) := by
    let φ : Gal(Ω/K) := K.fixingSubgroupEquiv ⟨τ, hτ⟩
    simpa only [φ, coe_fixingSubgroupEquiv_apply] using
      (transcendental_algHom_iff φ φ.injective).2 ht
  have hst : Transcendental (adj K s) t := transcendental_adj_exchange ht hs
  have hrt' : Transcendental (adj K r) t := transcendental_adj_exchange ht hrt
  have hrτ' : Transcendental (adj K r) (τ t) := transcendental_adj_exchange hτt hrτ
  have hsr : Transcendental (adj (adj K t) r) s := transcendental_adj_exchange hs hrts
  -- move `t` to `r`, fixing `s`
  obtain ⟨τ₁, hτ₁, rfl⟩ := hst.exists_mem_fixingSubgroup_apply_eq hrs
  -- move `t` to `τ t`, fixing `r`
  obtain ⟨τ₂, hτ₂, hτ₂t⟩ := hrt'.exists_mem_fixingSubgroup_apply_eq hrτ'
  have hτ₁' := mem_fixingSubgroup_restrictScalars_adjoin_simple.1 hτ₁
  have hτ₂' := mem_fixingSubgroup_restrictScalars_adjoin_simple.1 hτ₂
  have h₁ : ρ τ₁ e = e := apply_eq_of_moves hsemi hτ₁'.1 hτ₁'.2 hsr
    hd hU (mem_fixedBy.1 hy _ hτ₁) hsy hc hdc
  have h₂ : ρ (τ₁⁻¹ * τ₂ * τ₁) e = e := mem_fixedBy.1 he _ <|
    inv_mul_mul_mem_fixingSubgroup_restrictScalars_adjoin_simple hτ₁'.1 hτ₂
  have h₃ : ρ (τ₂⁻¹ * τ) e = e := mem_fixedBy.1 he _ <|
    mem_fixingSubgroup_restrictScalars_adjoin_simple.2
      ⟨mul_mem (inv_mem hτ₂'.1) hτ, by simp [← hτ₂t]⟩
  calc ρ τ e = ρ τ₂ (ρ (τ₂⁻¹ * τ) e) := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    _ = ρ τ₂ (ρ τ₁ e) := by rw [h₃, h₁]
    _ = ρ τ₁ (ρ (τ₁⁻¹ * τ₂ * τ₁) e) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]; group
    _ = e := by rw [h₂, h₁]

/-- The step from `K(t)` to `K` for `t` transcendental over `K`. -/
private theorem mem_span_of_adj [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} (hK : K.FG) {t : Ω} (ht : Transcendental K t) {w : V}
    (hspan : Submodule.span Ω (fixedBy ρ (adj K t) : Set V) = ⊤)
    (hw : w ∈ fixedBy ρ (adj K t)) :
    w ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
  obtain ⟨s, hs⟩ := exists_transcendental_of_trdeg_lt
    ((hK.restrictScalars_adjoin (Set.finite_singleton t)).trdeg_lt_aleph0.trans_le hΩ)
  have hle (K' : IntermediateField E Ω) (x : Ω) : K' ≤ adj K' x := le_of_isScalarTower
  obtain ⟨σ, hσ, rfl⟩ := ht.exists_mem_fixingSubgroup_apply_eq
    (hs.of_tower_top_of_subalgebra_le (hle K t))
  let b := Module.Basis.ofSpan hspan.ge
  have hb (i) : b i ∈ fixedBy ρ (adj K t) := Module.Basis.ofSpan_subset hspan.ge ⟨i, rfl⟩
  set y := ρ σ w with hyw
  have hy : y ∈ fixedBy ρ (adj K (σ t)) := by
    refine ρ.invariants_comp_subtype_antitone (fun g hg ↦ ?_)
      ((ρ.map_invariants_comp_subtype σ _).le (Submodule.mem_map_of_mem hw))
    exact ⟨σ⁻¹ * g * σ, inv_mul_mul_mem_fixingSubgroup_restrictScalars_adjoin_simple hσ hg,
      by simp [mul_assoc]⟩
  have hrepr (i) : b.repr y i ∈ adj (adj K t) (σ t) :=
    repr_mem hsemi b
      (fun i ↦ ρ.invariants_comp_subtype_antitone (fixingSubgroup_antitone (hle _ _)) (hb i))
      (ρ.invariants_comp_subtype_antitone (fixingSubgroup_antitone <|
        TauCeti.IntermediateField.restrictScalars_adjoin_le_of_le (hle K t) {σ t}) hy) i
  obtain ⟨q, P, hq, hsy⟩ :=
    b.exists_aeval_smul_eq_sum_of_repr_mem fun i ↦ (mem_restrictScalars E).1 (hrepr i)
  let d : Ω[X] := q.map (algebraMap _ Ω)
  let U : PolynomialModule Ω V := ∑ i ∈ (b.repr y).support,
    (P i).map (algebraMap _ Ω) • PolynomialModule.single Ω 0 (b i)
  have hd (x : Ω) : d.eval x = aeval x q := eval_map_algebraMap q x
  have hU (x : Ω) :
      PolynomialModule.eval x U = ∑ i ∈ (b.repr y).support, aeval x (P i) • b i := by
    simp [U, eval_map_algebraMap]
  have hUK (c : Ω) (hc : c ∈ (K : Set Ω) \ {x | IsRoot d x}) :
      PolynomialModule.eval c U ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
    have hdc : d.eval c ≠ 0 := by simpa [IsRoot.def] using hc.2
    have := specialize_mem_fixedBy hΩ hsemi hK ht hs (d := d) (U := U)
      (fun g hg x ↦ by simp only [hd, apply_aeval_of_mem_fixingSubgroup hg])
      (fun g hg x ↦ by simp only [hU, map_sum, hsemi, apply_aeval_of_mem_fixingSubgroup hg,
        mem_fixedBy.1 (hb _) g hg])
      hy (by rwa [hd, hU]) hc.1 hdc
    rw [← smul_inv_smul₀ hdc (PolynomialModule.eval c U)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span this)
  have hinf : ((K : Set Ω) \ {x | IsRoot d x}).Infinite := by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
    refine Set.Infinite.sdiff (Set.infinite_of_injective_forall_mem
      (Nat.cast_injective (R := Ω)) fun n ↦ _root_.natCast_mem K n) (finite_setOfPred_isRoot ?_)
    rintro h
    exact hq (by rw [← hd, h, eval_zero])
  have hys : y ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
    rw [← inv_smul_smul₀ hq y, hsy, ← hU]
    exact Submodule.smul_mem _ _ (PolynomialModule.eval_mem_of_infinite hinf hUK _)
  simpa [hyw, ← mul_apply_eq_comp, ← map_mul] using apply_mem_span_fixedBy hsemi (inv_mem hσ) hys

/-- The step from `K(x)` to `K` for `x` algebraic over `K`. -/
private theorem mem_span_of_adj_algebraic
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} {x : Ω} (hx : IsAlgebraic K x) {w : V}
    (hw : w ∈ fixedBy ρ (adj K x)) :
    w ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
  have hle : K ≤ adj K x := le_of_isScalarTower
  have hadj : extendScalars hle = K⟮x⟯ :=
    restrictScalars_injective E (extendScalars_restrictScalars hle)
  have := adjoin.finiteDimensional hx.isIntegral
  have : ((adj K x).fixingSubgroup.comap K.fixingSubgroup.subtype).FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.comap_subtype, ← Subgroup.relIndex,
      relIndex_fixingSubgroup_eq_index_extendScalars hle, hadj]
    exact Subgroup.FiniteIndex.index_ne_zero
  exact mem_span_invariants_of_finiteIndex (F := Ω) (τ := ρ.comp K.fixingSubgroup.subtype)
    K.fixingSubgroup.subtype (adj K x).fixingSubgroup
    -- `IntermediateField.fixingSubgroup` and `fixedField` are by definition the fixing subgroup and
    -- the fixed points of the action on `Ω`.
    (fixingSubgroup_le ((le_fixedField_iff_le_fixingSubgroup _ _).2 le_rfl))
    (fun g a v ↦ by simpa [AlgEquiv.smul_def] using hsemi g a v) fun g hg ↦ mem_fixedBy.1 hw g hg

/-- **Semilinear descent from a finitely generated extension.** Let `E` be a field of characteristic
zero, `Ω` an algebraically closed extension of `E` of infinite transcendence degree and `ρ` a
semilinear representation of `Gal(Ω/E)` on an `Ω`-vector space `V`. If, for some finitely generated
extension `L` of `E` in `Ω`, the vectors fixed by the automorphisms over `L` span `V`, then so do
the vectors fixed by all of `Gal(Ω/E)`. -/
theorem span_invariants_eq_top_of_fg [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {L : IntermediateField E Ω} (hL : L.FG)
    (hspan : Submodule.span Ω
      (Representation.invariants (ρ.comp L.fixingSubgroup.subtype) : Set V) = ⊤) :
    Submodule.span Ω (ρ.invariants : Set V) = ⊤ := by
  suffices L.FG ∧ (Submodule.span Ω (fixedBy ρ L : Set V) = ⊤ →
      Submodule.span Ω (ρ.invariants : Set V) = ⊤) from this.right hspan
  refine induction_on_adjoin_fg (motive := fun L ↦ L.FG ∧ (Submodule.span Ω (fixedBy ρ L : Set V)
    = ⊤ → Submodule.span Ω (ρ.invariants : Set V) = ⊤)) ⟨fg_bot, fun h ↦ ?_⟩
    (fun K x ⟨hK, h⟩ ↦ ⟨hK.restrictScalars_adjoin (Set.finite_singleton x), fun hx ↦ h ?_⟩) L hL
  · rw [← h]
    congr 2
    ext v
    simp [Representation.mem_invariants]
  · rw [eq_top_iff]
    refine hx.ge.trans (Submodule.span_le.2 fun w hw ↦ ?_)
    by_cases hxK : IsAlgebraic K x
    · exact mem_span_of_adj_algebraic hsemi hxK hw
    · exact mem_span_of_adj hΩ hsemi hK hxK hx hw

/-- Let `E` be a field of characteristic zero and `Ω` an algebraically closed extension of `E` of
infinite transcendence degree. A semilinear representation of `Gal(Ω/E)` on an `Ω`-vector space is
spanned by its invariant vectors if and only if it is spanned by the vectors fixed by the
automorphisms over some finitely generated extension of `E` in `Ω`. -/
theorem span_invariants_eq_top_iff_exists_fg [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v) :
    Submodule.span Ω (ρ.invariants : Set V) = ⊤ ↔ ∃ L : IntermediateField E Ω, L.FG ∧
      Submodule.span Ω
        (Representation.invariants (ρ.comp L.fixingSubgroup.subtype) : Set V) = ⊤ := by
  refine ⟨fun h ↦ ⟨⊥, fg_bot, ?_⟩, fun ⟨L, hL, h⟩ ↦ span_invariants_eq_top_of_fg hΩ hsemi hL h⟩
  rw [eq_top_iff, ← h]
  exact Submodule.span_mono (ρ.invariants_le_invariants_comp _)

/-- **Effectivity of a semilinear system split over a finitely generated extension.** Under the
assumptions of `span_invariants_eq_top_of_fg`, and if the actions of `E` and `Ω` on `V` are
compatible (`IsScalarTower E Ω V`), the canonical map `Ω ⊗[E] ρ.invariants → V` is bijective: the
invariant vectors are an `E`-form of `V`. -/
theorem liftBaseChange_invariants_bijective_of_fg [IsAlgClosed Ω] [CharZero E]
    [IsScalarTower E Ω V] (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {L : IntermediateField E Ω} (hL : L.FG)
    (hspan : Submodule.span Ω
      (Representation.invariants (ρ.comp L.fixingSubgroup.subtype) : Set V) = ⊤) :
    Function.Bijective (ρ.invariants.subtype.liftBaseChange Ω) :=
  liftBaseChange_invariants_bijective_of_span_eq_top (by simpa only [AlgEquiv.smul_def] using hsemi)
    (span_invariants_eq_top_of_fg hΩ hsemi hL hspan)

/-- **Effectivity for algebras.** Let `E` be a field of characteristic zero and `Ω` an algebraically
closed extension of `E` of infinite transcendence degree. Let `act` be an action of `Gal(Ω/E)` on an
`Ω`-algebra `A`, not necessarily commutative, by `E`-algebra automorphisms that is semilinear over
`Ω`, and let `S` be its fixed `E`-subalgebra. If the elements fixed by the automorphisms over some
finitely generated extension `L` of `E` span `A`, then `A` is the base change of `S`. -/
theorem _root_.MonoidHom.isBaseChange_fixedSubalgebra_of_fg {A : Type*} [Ring A] [Algebra E A]
    [Algebra Ω A] [IsScalarTower E Ω A] [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω) (act : Gal(Ω/E) →* (A ≃ₐ[E] A))
    (hact : ∀ g (a : Ω) x, act g (a • x) = g a • act g x) {L : IntermediateField E Ω} (hL : L.FG)
    (hspan : Submodule.span Ω {x : A | ∀ g ∈ L.fixingSubgroup, act g x = x} = ⊤)
    (S : Subalgebra E A) (hS : ∀ x, x ∈ S ↔ ∀ g, act g x = x) :
    IsBaseChange Ω S.val.toLinearMap := by
  have h := liftBaseChange_invariants_bijective_of_fg (ρ := act.toRepresentation) hΩ
    (fun g a x ↦ by simpa using hact g a x) hL (by
      rw [← hspan]
      congr 1
      ext x
      simp [Representation.mem_invariants])
  have hinv : act.toRepresentation.invariants = Subalgebra.toSubmodule S := by
    ext x
    simp [Representation.mem_invariants, hS]
  rw [hinv, Subalgebra.toSubmodule_subtype] at h
  exact IsBaseChange.iff_liftBaseChange_bijective.mpr h

end TauCeti.GaloisDescent
