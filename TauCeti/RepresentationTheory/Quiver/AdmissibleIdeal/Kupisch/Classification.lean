/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Kupisch.Basic
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.Algebra.Module.Equiv.Length
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Isomorphism
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Presentation
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Map
import TauCeti.RingTheory.Serial.Opposite

/-!
# Classification of left serial and Nakayama algebras by Kupisch series

A left serial bound quiver algebra is determined up to isomorphism by its quiver and its
Kupisch series. Two of them are isomorphic, as algebras or only as rings, exactly when some
bijection of the vertices preserves the existence of arrows and the projective lengths
(`TauCeti.IsAdmissibleIdeal.nonempty_algEquiv_iff_exists_equiv`). Since
at most one arrow leaves each vertex, no information on the arrows is lost.

Every finite-dimensional left serial algebra whose radical quotient is a product of copies of the
base field occurs: it is the algebra of a permitted Kupisch series on a finite quiver
(`CompleteOrthogonalIdempotents.exists_algEquiv_quotient_kupischIdeal`). For Nakayama
algebras at most one arrow also enters each vertex. The base field is arbitrary.

## References

* R. Farnsteiner, *Nakayama algebras: Kupisch series and Morita type* (2006), p. 3, where the
  Kupisch series of a connected Nakayama algebra over an algebraically closed field determines
  its Morita equivalence class.
* W. Crawley-Boevey, *Representations of Algebras* (2025), §1.11.
-/

public section

namespace TauCeti

open PathAlgebra

universe u u' v v' w w' t

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q] {R : Type u'} [Quiver.{v'} R]
  [Finite R]

/-- A ring isomorphism of quotients of path algebras that sends the idempotent of `i` to that of
`j` identifies the Kupisch entries at these vertices. -/
theorem _root_.Ideal.kupischSeries_eq_of_ringEquiv {k' : Type w'} [Ring k] [Ring k']
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] {I' : Ideal (pathAlgebra k' R)} [I'.IsTwoSided]
    (ψ : (pathAlgebra k Q ⧸ I) ≃+* (pathAlgebra k' R ⧸ I')) {i : Q} {j : R}
    (hψ : ψ (Ideal.Quotient.mk I (vertexIdempotent k i)) =
      Ideal.Quotient.mk I' (vertexIdempotent k' j)) :
    I.kupischSeries i = I'.kupischSeries j := by
  let := RingHomInvPair.of_ringEquiv ψ
  let := RingHomInvPair.symm (ψ : (pathAlgebra k Q ⧸ I) →+* (pathAlgebra k' R ⧸ I'))
    (ψ.symm : (pathAlgebra k' R ⧸ I') →+* (pathAlgebra k Q ⧸ I))
  have hmap : Submodule.map ψ.toSemilinearEquiv.toLinearMap
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}) =
      Ideal.span {Ideal.Quotient.mk I' (vertexIdempotent k' j)} := by
    rw [Ideal.span, Submodule.map_span, Set.image_singleton, ← hψ]
    rfl
  rw [I.kupischSeries_def, I'.kupischSeries_def, ← hmap]
  exact congrArg ENat.toNat (ψ.toSemilinearEquiv.submoduleMap _).length_eq_of_semilinear

section Transport

variable [CommRing k] {c : Q → ℕ} {c' : R → ℕ}

/-- A prefunctor that is bijective on vertices and does not increase the prescribed lengths
carries one ideal into the other. -/
private theorem mapAlgHom_mem_kupischIdeal (φ : Q ⥤q R) (hφ : Function.Bijective φ.obj)
    (h : ∀ i, c' (φ.obj i) ≤ c i) {x : pathAlgebra k Q} (hx : x ∈ kupischIdeal k c) :
    mapAlgHom k φ hφ x ∈ kupischIdeal k c' := by
  suffices kupischIdeal k c ≤ (kupischIdeal k c').comap (mapAlgHom k φ hφ).toRingHom from this hx
  rw [kupischIdeal_def]
  apply le_trans (TwoSidedIdeal.asIdeal.monotone (TwoSidedIdeal.span_le.mpr ?_))
    (Ideal.asIdeal_toTwoSided _).le
  rintro _ ⟨⟨i, j, p⟩, hp, rfl⟩
  refine Ideal.mem_toTwoSided.mpr (Ideal.mem_comap.mpr ?_)
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mapAlgHom_ofPath, Prefunctor.mapTotalPath_mk]
  have hp' : p.length = c i := hp
  exact ofPath_mem_kupischIdeal (by rw [Prefunctor.length_mapPath, hp']; exact h i)

/-- An isomorphism of quivers that respects the prescribed lengths induces an isomorphism of the
monomial algebras they define. -/
theorem nonempty_algEquiv_quotient_kupischIdeal (φ : Q ⥤q R) (ψ : R ⥤q Q)
    (hφψ : φ.comp ψ = Prefunctor.id Q) (hψφ : ψ.comp φ = Prefunctor.id R)
    (h : ∀ i, c' (φ.obj i) = c i) :
    Nonempty ((pathAlgebra k Q ⧸ kupischIdeal k c) ≃ₐ[k] pathAlgebra k R ⧸ kupischIdeal k c') := by
  let f := mapAlgEquiv k φ ψ hφψ hψφ
  have hψ (j : R) : c (ψ.obj j) = c' j := by
    have hj : φ.obj (ψ.obj j) = j := congrArg (fun χ : R ⥤q R ↦ χ.obj j) hψφ
    rw [← h, hj]
  refine ⟨Ideal.quotientEquivAlg _ _ f (le_antisymm (fun y hy ↦ ?_) (Ideal.map_le_iff_le_comap.mpr
    fun x hx ↦ Ideal.mem_comap.mpr ?_))⟩
  · have hy' : f.symm y ∈ kupischIdeal k c := by
      rw [mapAlgEquiv_symm_apply]
      exact mapAlgHom_mem_kupischIdeal ψ _ (fun j ↦ (hψ j).le) hy
    simpa using Ideal.mem_map_of_mem (f : pathAlgebra k Q →+* pathAlgebra k R) hy'
  · rw [RingHom.coe_coe, mapAlgEquiv_apply]
    exact mapAlgHom_mem_kupischIdeal φ _ (fun i ↦ (h i).le) hx

end Transport

omit [Finite Q] [Finite R] in
/-- If there is at most one arrow between any two vertices, a bijection of the vertices that
preserves and reflects the existence of arrows is an isomorphism of quivers. -/
private theorem exists_prefunctor_of_equiv [∀ i j : Q, Subsingleton (i ⟶ j)]
    [∀ i j : R, Subsingleton (i ⟶ j)] (σ : Q ≃ R)
    (hσ : ∀ i j, Nonempty (i ⟶ j) ↔ Nonempty (σ i ⟶ σ j)) :
    ∃ (φ : Q ⥤q R) (ψ : R ⥤q Q), φ.comp ψ = Prefunctor.id Q ∧ ψ.comp φ = Prefunctor.id R ∧
      ∀ i, φ.obj i = σ i := by
  have hσ' (i j : R) (a : i ⟶ j) : Nonempty (σ.symm i ⟶ σ.symm j) :=
    (hσ _ _).mpr (by simpa using ⟨a⟩)
  let φ : Q ⥤q R := ⟨σ, fun {i j} a ↦ ((hσ i j).mp ⟨a⟩).some⟩
  let ψ : R ⥤q Q := ⟨σ.symm, fun {i j} a ↦ (hσ' i j a).some⟩
  refine ⟨φ, ψ, ?_, ?_, fun _ ↦ rfl⟩
  · refine Prefunctor.hext (fun i ↦ σ.symm_apply_apply i) fun a ↦ ?_
    exact Subsingleton.helim (by simp [φ, ψ]) _ _
  · refine Prefunctor.hext (fun i ↦ σ.apply_symm_apply i) fun a ↦ ?_
    exact Subsingleton.helim (by simp [φ, ψ]) _ _

namespace IsAdmissibleIdeal

section Field

variable {k' : Type w'} [Field k] [Field k'] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Isomorphic bound quiver algebras have the same Kupisch series, up to a bijection of the
vertices that preserves and reflects the existence of arrows. The isomorphism need not be linear
over the base fields. -/
theorem exists_equiv_of_ringEquiv {I' : Ideal (pathAlgebra k' R)} [I'.IsTwoSided]
    (hI : IsAdmissibleIdeal I) (hI' : IsAdmissibleIdeal I')
    (φ : (pathAlgebra k Q ⧸ I) ≃+* (pathAlgebra k' R ⧸ I')) :
    ∃ σ : Q ≃ R, (∀ i j, Nonempty (i ⟶ j) ↔ Nonempty (σ i ⟶ σ j)) ∧
      ∀ i, I'.kupischSeries (σ i) = I.kupischSeries i := by
  obtain ⟨σ, u, hu⟩ := hI.exists_equiv_units_mul_vertexIdempotent_mul hI' φ
  let ψ := φ.trans (MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct u⁻¹))
  have hψ (i : Q) : ψ (Ideal.Quotient.mk I (vertexIdempotent k i)) =
      Ideal.Quotient.mk I' (vertexIdempotent k' (σ i)) := by
    simpa [ψ, ConjAct.units_smul_def] using hu i
  exact ⟨σ, hI.nonempty_hom_iff_of_ringEquiv hI' ψ hψ,
    fun i ↦ (Ideal.kupischSeries_eq_of_ringEquiv ψ (hψ i)).symm⟩

/-- **Left serial algebras are classified by quiver and Kupisch series.** Two left serial bound
quiver algebras over a field are isomorphic exactly when a bijection of the vertices preserves
the existence of arrows and the lengths of the vertex projectives. In particular this applies to
Nakayama algebras. -/
theorem nonempty_algEquiv_iff_exists_equiv {I' : Ideal (pathAlgebra k R)} [I'.IsTwoSided]
    (hI : IsAdmissibleIdeal I) (hI' : IsAdmissibleIdeal I')
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (h' : IsLeftSerial (pathAlgebra k R ⧸ I')) :
    Nonempty ((pathAlgebra k Q ⧸ I) ≃ₐ[k] pathAlgebra k R ⧸ I') ↔
      ∃ σ : Q ≃ R, (∀ i j, Nonempty (i ⟶ j) ↔ Nonempty (σ i ⟶ σ j)) ∧
        ∀ i, I'.kupischSeries (σ i) = I.kupischSeries i := by
  refine ⟨fun ⟨φ⟩ ↦ hI.exists_equiv_of_ringEquiv hI' φ.toRingEquiv, ?_⟩
  rintro ⟨σ, hσ, hc⟩
  have hout := hI.isLeftSerial_iff.mp h
  have hout' := hI'.isLeftSerial_iff.mp h'
  have (i j : Q) : Subsingleton (i ⟶ j) := (sigma_mk_injective (i := j)).subsingleton
  have (i j : R) : Subsingleton (i ⟶ j) := (sigma_mk_injective (i := j)).subsingleton
  obtain ⟨φ, ψ, hφψ, hψφ, hφ⟩ := exists_prefunctor_of_equiv σ hσ
  obtain ⟨f⟩ := nonempty_algEquiv_quotient_kupischIdeal (k := k) (c := I.kupischSeries)
    (c' := I'.kupischSeries) φ ψ hφψ hψφ fun i ↦ by rw [hφ, hc]
  exact ⟨(Ideal.quotientEquivAlgOfEq k (hI.eq_kupischIdeal_kupischSeries h)).trans
    (f.trans (Ideal.quotientEquivAlgOfEq k (hI'.eq_kupischIdeal_kupischSeries h')).symm)⟩

end Field

end IsAdmissibleIdeal

/-- **Every split basic left serial algebra comes from a Kupisch series.** Let `A` be a
finite-dimensional left serial algebra over a field with a complete family of nonzero orthogonal
idempotents whose classes span the radical quotient. Then `A` is the algebra of a permitted
Kupisch series on a quiver whose vertices index the family and in which at most one arrow leaves
each vertex. If `A` is a Nakayama algebra, at most one arrow enters each vertex as well. -/
theorem _root_.CompleteOrthogonalIdempotents.exists_algEquiv_quotient_kupischIdeal [Field k]
    {A : Type w'} [Ring A] [Algebra k A] [FiniteDimensional k A] {V : Type u} [Fintype V]
    {e : V → A} (he : CompleteOrthogonalIdempotents e) (hne : ∀ i, e i ≠ 0)
    (hquot : Submodule.span k
      (Set.range fun i ↦ Ideal.Quotient.mk (Ring.jacobson A) (e i)) = ⊤)
    (h : IsLeftSerial A) :
    ∃ (_ : Quiver.{t} V) (c : V → ℕ), IsKupischSeries c ∧
      (∀ i : V, Subsingleton (Σ j : V, i ⟶ j)) ∧
      (IsNakayama A → ∀ i : V, Subsingleton (Σ j : V, j ⟶ i)) ∧
      Nonempty (A ≃ₐ[k] pathAlgebra k V ⧸ kupischIdeal k c) := by
  obtain ⟨hV, -, F, hF, hI, -⟩ :=
    he.exists_surjective_pathAlgebra_isAdmissibleIdeal_ker hne hquot
  let E := Ideal.quotientKerAlgEquivOfSurjective hF
  have hs := h.of_ringEquiv E.symm.toRingEquiv
  refine ⟨hV, _, hI.isKupischSeries hs, hI.isLeftSerial_iff.mp hs, fun hA i ↦ ?_, ⟨E.symm.trans
    (Ideal.quotientEquivAlgOfEq k (hI.eq_kupischIdeal_kupischSeries hs))⟩⟩
  exact hI.isLeftSerial_op_iff.mp (hA.isLeftSerial_op.of_ringEquiv E.symm.toRingEquiv.op) i

end TauCeti
