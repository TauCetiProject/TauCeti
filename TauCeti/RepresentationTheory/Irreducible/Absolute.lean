/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.End
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility of representations

`Representation.IsAbsolutelyIrreducible` expresses absolute irreducibility by Burnside's
span criterion, avoiding extension of scalars. In finite dimension, the criterion is equivalent
to irreducibility after extending scalars to an algebraic closure; for matrix representations this
is `Representation.isAbsolutelyIrreducible_ofGL_iff_isIrreducible_map`, in
`TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL`.
`Representation.isAbsolutelyIrreducible_of_finrank_eq_one` shows that every representation
on a one-dimensional space is absolutely irreducible. An absolutely irreducible representation is
finite-dimensional, its monoid algebra maps onto its endomorphisms
(`Representation.IsAbsolutelyIrreducible.asAlgebraHom_surjective`, and onto those of
`ρ.asModule` by `Representation.IsAbsolutelyIrreducible.lsmul_surjective`), and it is irreducible
(`Representation.IsAbsolutelyIrreducible.isIrreducible`). Conversely, over an algebraically closed
field every finite-dimensional irreducible representation is absolutely irreducible
(`Representation.IsIrreducible.isAbsolutelyIrreducible`), and over any field so is one whose
endomorphism ring is one-dimensional
(`Representation.IsIrreducible.isAbsolutelyIrreducible_of_finrank_end_eq_one`). The equivariant
endomorphisms are scalars as soon as some element of the monoid algebra acts with rank one
(`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul`).
Absolute irreducibility is invariant under equivalence
(`Representation.Equiv.isAbsolutelyIrreducible_iff`), so it suffices to know it for
representations on the coordinate spaces `Fin n → k`
(`Representation.IsIrreducible.isAbsolutelyIrreducible_of_forall_fin`).
`Representation.exists_smul_eq_of_commute_of_span_range_eq_top` shows that when
`Module.End k V` is a central `k`-algebra (for example, when `V` is free), every endomorphism
commuting with a representation whose image spans `Module.End k V` is scalar. Over a domain, central
idempotents of the monoid algebra then act as `0` or `1`
(`Representation.asAlgebraHom_eq_zero_or_eq_one_of_span_range_eq_top`).

## References

* J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)*,
  Duke Math. J. 54 (1987), 179–230, §1.1, p. 180.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), 801–896, §4, p. 812.
-/

public section

namespace Representation

section Field

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A representation `ρ` over a field is absolutely irreducible in Burnside's formulation if
`V` is nonzero and finite-dimensional, and the linear span of the image of `ρ` is all of
`Module.End k V` (Serre 1987, §1.1, p. 180). -/
structure IsAbsolutelyIrreducible (ρ : Representation k G V) : Prop where
  /-- Positive `Module.finrank` excludes both the zero space and infinite-dimensional spaces. -/
  finrank_pos : 0 < Module.finrank k V
  /-- The operators `ρ g` span `Module.End k V`. -/
  span_range_eq_top : Submodule.span k (Set.range ρ) = ⊤

/-- Absolute irreducibility is equivalent to positive `Module.finrank` and full image span. This is
intentionally not a simp lemma, so `simp` preserves the abstraction of `IsAbsolutelyIrreducible`. -/
-- Keep this out of the simp set: rewriting the predicate loses its abstraction.
theorem isAbsolutelyIrreducible_iff {ρ : Representation k G V} :
    ρ.IsAbsolutelyIrreducible ↔
      0 < Module.finrank k V ∧ Submodule.span k (Set.range ρ) = ⊤ :=
  ⟨fun h => ⟨h.finrank_pos, h.span_range_eq_top⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A representation on a one-dimensional vector space `V` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_finrank_eq_one (ρ : Representation k G V)
    (h : Module.finrank k V = 1) : ρ.IsAbsolutelyIrreducible := by
  have hpos : 0 < Module.finrank k V := h.symm ▸ Nat.zero_lt_one
  have hspan : Submodule.span k (Set.range ρ) = ⊤ := span_range_eq_top_of_finrank_eq_one ρ h
  exact isAbsolutelyIrreducible_iff.mpr ⟨hpos, hspan⟩

open scoped MonoidAlgebra in
/-- **An absolutely irreducible representation exhausts the endomorphisms**: `k[G] → End_k(V)` is
surjective, since its range is the span of the operators `ρ g`. -/
theorem IsAbsolutelyIrreducible.asAlgebraHom_surjective {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) : Function.Surjective ρ.asAlgebraHom :=
  (asAlgebraHom_surjective_iff_span_range_eq_top ρ).mpr h.span_range_eq_top

open scoped MonoidAlgebra in
/-- The action of `k[G]` on `ρ.asModule` exhausts its endomorphisms when `ρ` is absolutely
irreducible. -/
theorem IsAbsolutelyIrreducible.lsmul_surjective {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) :
    Function.Surjective (Algebra.lsmul k k ρ.asModule : k[G] →ₐ[k] Module.End k ρ.asModule) := by
  intro T
  obtain ⟨a, ha⟩ := h.asAlgebraHom_surjective (ρ.asModuleEquiv.conj T)
  refine ⟨a, ρ.asModuleEquiv.conj.injective ?_⟩
  rw [← asAlgebraHom_eq_conj_lsmul, ha]

/-- The carrier of an absolutely irreducible representation is finite-dimensional. -/
theorem IsAbsolutelyIrreducible.finiteDimensional {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) : FiniteDimensional k V :=
  Module.finite_of_finrank_pos h.finrank_pos

/-- **Absolutely irreducible representations are irreducible.** -/
theorem IsAbsolutelyIrreducible.isIrreducible {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) : ρ.IsIrreducible :=
  have : Nontrivial V := Module.nontrivial_of_finrank_pos h.finrank_pos
  isIrreducible_of_asAlgebraHom_surjective ρ h.asAlgebraHom_surjective

/-- **Over an algebraically closed field, irreducible representations are absolutely
irreducible**: by Burnside's theorem the image of a finite-dimensional irreducible representation
spans all endomorphisms. -/
theorem IsIrreducible.isAbsolutelyIrreducible [IsAlgClosed k] [FiniteDimensional k V]
    {ρ : Representation k G V} (h : ρ.IsIrreducible) : ρ.IsAbsolutelyIrreducible :=
  have : Nontrivial V := h.nontrivial
  ⟨Module.finrank_pos, span_range_eq_top_of_isIrreducible h⟩

/-- **An irreducible representation whose equivariant endomorphisms are all scalars is
absolutely irreducible**: Jacobson density in spanning form
(`Representation.span_range_eq_top_of_algebraMap_intertwiningMap_surjective`) says the
operators `ρ g` span `Module.End k V` as soon as every intertwiner is a scalar, i.e. as soon
as `algebraMap k (IntertwiningMap ρ ρ)` is surjective. -/
theorem IsIrreducible.isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective
    [FiniteDimensional k V] {ρ : Representation k G V} (hρ : ρ.IsIrreducible)
    (h : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) :
    ρ.IsAbsolutelyIrreducible :=
  ⟨hρ.finrank_pos, span_range_eq_top_of_algebraMap_intertwiningMap_surjective hρ h⟩

open scoped MonoidAlgebra in
/-- **An irreducible representation on which some element of the monoid algebra acts as an operator
of rank one has only scalar equivariant endomorphisms.** If `a` acts with values in the line of `e`,
then an equivariant endomorphism `f` multiplies a nonzero value of `a` by a scalar `c`, so `f - c`
is not injective, and it vanishes by Schur's lemma. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) {a : k[G]} {e : V}
    (ha : ∀ v, ∃ c : k, ρ.asAlgebraHom a v = c • e) (ha0 : ρ.asAlgebraHom a ≠ 0) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  obtain ⟨v, hv⟩ : ∃ v, ρ.asAlgebraHom a v ≠ 0 := by
    by_contra! h
    exact ha0 (LinearMap.ext h)
  obtain ⟨c, hc⟩ := ha v
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv (by rw [hc, zero_smul])
  refine ⟨fun x y hxy ↦ ?_, fun f ↦ ?_⟩
  · have h := DFunLike.congr_fun hxy (ρ.asAlgebraHom a v)
    simp only [IntertwiningMap.algebraMap_apply, IntertwiningMap.smul_apply,
      IntertwiningMap.coe_one, id_eq] at h
    exact smul_left_injective k hv h
  · obtain ⟨d, hd⟩ := ha (f v)
    have hf : f (ρ.asAlgebraHom a v) = (d * c⁻¹) • ρ.asAlgebraHom a v := by
      rw [f.apply_asAlgebraHom, hd, hc, mul_smul, inv_smul_smul₀ hc0]
    refine ⟨d * c⁻¹, (sub_eq_zero.mp <| (IsIrreducible.injective_or_eq_zero
      (f - algebraMap k _ _)).resolve_left fun hinj ↦ hv (hinj ?_)).symm⟩
    rw [map_zero, IntertwiningMap.coe_sub, Pi.sub_apply, hf, IntertwiningMap.algebraMap_apply,
      IntertwiningMap.smul_apply, IntertwiningMap.coe_one, id_eq, sub_self]

open scoped MonoidAlgebra in
/-- **An irreducible representation with one-dimensional endomorphism ring is absolutely
irreducible.** The hypothesis is stated for the `k[G]`-linear endomorphisms of `ρ.asModule`, which
are the self-intertwiners of `ρ` (`Representation.IntertwiningMap.equivAlgEnd`). -/
theorem IsIrreducible.isAbsolutelyIrreducible_of_finrank_end_eq_one [FiniteDimensional k V]
    {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (h : Module.finrank k (Module.End k[G] ρ.asModule) = 1) :
    ρ.IsAbsolutelyIrreducible :=
  hρ.isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective fun f ↦
    let ⟨c, hc⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2
      (IntertwiningMap.equivAlgEnd ρ f)
    ⟨c, (IntertwiningMap.equivAlgEnd ρ).injective (by rw [AlgEquiv.commutes, hc])⟩

/-- The image of an absolutely irreducible representation under an equivalence is absolutely
irreducible: the operators `σ g` are the conjugates of the `ρ g` by the equivalence. -/
private theorem IsAbsolutelyIrreducible.of_equiv {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ)
    (h : ρ.IsAbsolutelyIrreducible) : σ.IsAbsolutelyIrreducible := by
  refine ⟨e.toLinearEquiv.finrank_eq ▸ h.finrank_pos, ?_⟩
  let c := e.toLinearEquiv.conj.toLinearMap
  have : Set.range σ = c '' Set.range ρ := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun g ↦ (e.conj_apply_self g).symm)
  rw [this, Submodule.span_image, h.span_range_eq_top, Submodule.map_top, LinearEquiv.range]

/-- **Absolute irreducibility is invariant under equivalence of representations.** -/
theorem Equiv.isAbsolutelyIrreducible_iff {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    ρ.IsAbsolutelyIrreducible ↔ σ.IsAbsolutelyIrreducible :=
  ⟨.of_equiv e, .of_equiv e.symm⟩

/-- If every irreducible representation of `G` on a coordinate space `Fin n → k` is absolutely
irreducible, then every finite-dimensional irreducible representation of `G` over `k` is
absolutely irreducible. -/
theorem IsIrreducible.isAbsolutelyIrreducible_of_forall_fin {W : Type*} [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] {σ : Representation k G W} (hσ : σ.IsIrreducible)
    (hsplit : ∀ (n : ℕ) (τ : Representation k G (Fin n → k)), τ.IsIrreducible →
      τ.IsAbsolutelyIrreducible) :
    σ.IsAbsolutelyIrreducible :=
  let e := σ.transportEquiv (Module.finBasis k W).equivFun
  e.isAbsolutelyIrreducible_iff.mpr (hsplit _ _ (e.isIrreducible hσ))

end Field

/-- If `Module.End k V` is a central `k`-algebra (for example, when `V` is free) and the image
of a representation `ρ` spans `Module.End k V`, then every endomorphism commuting with `ρ` is a
scalar multiple of the identity. -/
theorem exists_smul_eq_of_commute_of_span_range_eq_top
    {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
    [Algebra.IsCentral k (Module.End k V)] {ρ : Representation k G V}
    (hρ : Submodule.span k (Set.range ρ) = ⊤) {f : Module.End k V}
    (hf : ∀ g, Commute f (ρ g)) :
    ∃ c : k, c • (1 : Module.End k V) = f := by
  have hcomm : ∀ T ∈ Submodule.span k (Set.range ρ), Commute T f := by
    apply Commute.span_left
    rintro T ⟨g, hg⟩
    exact hg ▸ (hf g).symm
  have hcenter : f ∈ Subalgebra.center k (Module.End k V) :=
    Subalgebra.mem_center_iff.mpr fun T => (hcomm T (hρ ▸ Submodule.mem_top)).eq
  obtain ⟨c, rfl⟩ := (Algebra.IsCentral.mem_center_iff k).mp hcenter
  exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩

/-- Over a domain, if the image of a representation `ρ` on a free module spans all endomorphisms,
then every central idempotent of the monoid algebra acts as `0` or as `1`. Over a field,
`Representation.IsIrreducible.asAlgebraHom_eq_zero_or_eq_one` has the same conclusion for every
irreducible representation. -/
theorem asAlgebraHom_eq_zero_or_eq_one_of_span_range_eq_top
    {k G V : Type*} [CommRing k] [IsDomain k] [Monoid G] [AddCommGroup V] [Module k V]
    [Module.Free k V] {ρ : Representation k G V} (hρ : Submodule.span k (Set.range ρ) = ⊤)
    {f : MonoidAlgebra k G} (hf : IsIdempotentElem f)
    (hfc : f ∈ Subalgebra.center k (MonoidAlgebra k G)) :
    ρ.asAlgebraHom f = 0 ∨ ρ.asAlgebraHom f = 1 := by
  cases subsingleton_or_nontrivial V
  · exact .inl (Subsingleton.elim _ _)
  have hz := Submonoid.mem_center_iff.2 (Subalgebra.mem_center_iff.1 hfc)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_commute_of_span_range_eq_top (f := ρ.asAlgebraHom f) hρ
    fun g ↦ (commute_iff_eq _ _).2 <| LinearMap.ext fun v ↦ by
      simpa only [mul_apply_eq_comp, IntertwiningMap.centralAlgebraMul_apply] using
        IntertwiningMap.isIntertwining _ _ (IntertwiningMap.centralAlgebraMul ρ hz) g v
  have hcc : IsIdempotentElem c := by
    have := hf.map ρ.asAlgebraHom
    rw [← hc, IsIdempotentElem, smul_mul_smul_comm, one_mul] at this
    exact smul_left_injective k (M := Module.End k V) one_ne_zero this
  rw [← hc]
  exact (IsIdempotentElem.iff_eq_zero_or_one.1 hcc).imp (fun h ↦ by rw [h, zero_smul])
    fun h ↦ by rw [h, one_smul]

end Representation
