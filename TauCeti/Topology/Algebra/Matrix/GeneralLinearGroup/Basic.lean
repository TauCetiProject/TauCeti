/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EntriesAndInv
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Continuity of homomorphisms into the general linear group

For the units topology on `GL n A = Matrix.GeneralLinearGroup n A`, a homomorphism from a group
with continuous inversion into `GL n A` is continuous exactly when its matrix entries are
continuous: by `MonoidHom.continuous_iff_continuous_val` the inverse matrices `ρ(g)⁻¹ = ρ(g⁻¹)`
come for free, and a matrix-valued map is continuous exactly when its entries are. Assembling an
invertible matrix over a product `A × B` from its two components is continuous as well.

Entrywise application of a continuous ring homomorphism `f : R →+* S` is continuous
`GL n R → GL n S`, and it is inducing when `f` is. Neither needs commutative rings.

Entrywise application of a ring homomorphism `f : R →+* S` that is an open embedding, such as the
inclusion of an open subring, is an open embedding `GL n R → GL n S`: its range consists of the
invertible matrices whose entries and inverse entries lie in the open range of `f`.

Reindexing rows and columns along an equivalence `e : m ≃ n` is an isomorphism of topological
groups `GL m A ≃ₜ* GL n A` (`Matrix.GeneralLinearGroup.reindexContinuousMulEquiv`), the continuous
version of `Matrix.GeneralLinearGroup.reindex`: it is `Units.map` of the reindexing of matrices,
which is continuous, and so is its inverse. Hence reindexing along `Equiv.reindexGL` carries
closed subgroups to closed subgroups. Likewise transpose is an isomorphism of topological groups
`GL n A ≃ₜ* (GL n A)ᵐᵒᵖ` (`Matrix.GeneralLinearGroup.transposeContinuousMulEquiv`), the continuous
version of `Matrix.GeneralLinearGroup.transposeMulEquiv`.

## Main definitions

* `Matrix.GeneralLinearGroup.reindexContinuousMulEquiv`: `Matrix.GeneralLinearGroup.reindex` as an
  isomorphism of topological groups.
* `Matrix.GeneralLinearGroup.transposeContinuousMulEquiv`: transpose `GL n A ≃ₜ* (GL n A)ᵐᵒᵖ` as an
  isomorphism of topological groups.
* `Matrix.GeneralLinearGroup.mapContinuousMulEquiv`: change of scalars along a bicontinuous ring
  isomorphism, `Matrix.GeneralLinearGroup.mapEquiv`, as an isomorphism of topological groups.
* `Matrix.GeneralLinearGroup.piContinuousMulEquiv`: a continuous `K`-algebra splitting
  `e : A ≃A[K] (∀ i, R i)` induces `GL n A ≃ₜ* (∀ i, GL n (R i))`,
  `Matrix.GeneralLinearGroup.mapEquiv` followed by `Matrix.GeneralLinearGroup.piEquiv` as an
  isomorphism of topological groups.

## Main results

* `Equiv.continuous_reindexGL`: reindexing along `Equiv.reindexGL` is continuous.
* `Equiv.isClosed_map_reindexGL`: the reindexed image of a closed subgroup is closed.
* `MonoidHom.continuous_iff_continuous_matrix_elem`: continuity of a homomorphism into `GL n A`
  through its matrix entries.
* `Continuous.generalLinearGroup_mkOfDetNeZero`: a continuous family of matrices over a field with
  nonvanishing determinant is a continuous family in `GL n K`.
* `Matrix.GeneralLinearGroup.continuous_of_mul_eq_one_of_mul_eq_mul`: a retract `r` of a
  continuous family `R` of invertible matrices (`Q * P = 1`, `R x * P = P * r x`) is continuous.
* `Matrix.GeneralLinearGroup.continuous_entriesAndInv`: the entries of an invertible matrix and of
  its inverse depend continuously on the matrix.
* `Matrix.GeneralLinearGroup.isOpenMap_row`: taking a row of an invertible matrix is an open map
  when the square matrices have open units (`IsOpenUnits`).
* `Continuous.units_map_mapMatrix`, `Topology.IsInducing.units_map_mapMatrix`: for a ring
  homomorphism `f` between rings which need not be commutative, `GL n R → GL n S` is continuous,
  or inducing, when `f` is.
* `Topology.IsOpenEmbedding.generalLinearGroup_map`: `GL n R → GL n S` is an open embedding when
  `f` is.
* `Topology.IsOpenEmbedding.isOpen_of_range_generalLinearGroup_map_le`: a subgroup of `GL n S`
  containing the image of `GL n R` is open when `f` is an open embedding.
* `RingHom.discreteTopology_range_generalLinearGroup_map`: the image of `GL n R` in `GL n S` is
  discrete when the range of `f` is.
* `IsOpen.generalLinearGroup_ker_map_quotientMk`: the kernel of reduction modulo an open
  ideal is open in `GL n R`.
* `TauCeti.continuous_prodEquivGL`, `TauCeti.continuous_prodEquivGL_symm`: the isomorphism
  `GL n (A × B) ≃* GL n A × GL n B` and its inverse are continuous.
* `Matrix.GeneralLinearGroup.continuous_prodEquiv`,
  `Matrix.GeneralLinearGroup.continuous_prodEquiv_symm`: over commutative rings, Mathlib's
  isomorphism `GL n (R × S) ≃* GL n R × GL n S` and its inverse are continuous.
* `Matrix.GeneralLinearGroup.continuous_piEquiv`,
  `Matrix.GeneralLinearGroup.continuous_piEquiv_symm`: likewise for Mathlib's isomorphism
  `GL n (Π i, R i) ≃* Π i, GL n (R i)` and its inverse.
* `Matrix.GeneralLinearGroup.continuous_mapEquiv`: change of scalars along a continuous ring
  isomorphism is continuous.
* `Matrix.GeneralLinearGroup.eventually_eq_one_of_retract`: a matrix representation that is a
  retract of one that is eventually trivial on a neighborhood of `1` in `H'` is eventually trivial
  on a neighborhood of `1` in `H`.

## Provenance

`Matrix.GeneralLinearGroup.eventually_eq_one_of_retract` is adapted and generalized from the
away-from-`ℓ` clause of `New.GaloisRep.isFiniteTypeAt_of_retract` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated over any `[Semiring R]`, `[MulOne G]`,
`[MulOne G']`, and arbitrary sets `H`, `H'`.
-/

public section

/-- **Continuity into `GL n A` through the matrix entries.** For the units topology on `GL n A`, a
homomorphism `ρ : G →* GL n A` from a group with continuous inversion is continuous exactly when
every entry `g ↦ ρ(g)ᵢⱼ` is continuous; the inverse matrices are handled by
`MonoidHom.continuous_iff_continuous_val`. -/
theorem MonoidHom.continuous_iff_continuous_matrix_elem {G n A : Type*} [Group G]
    [TopologicalSpace G] [ContinuousInv G] [Fintype n] [DecidableEq n] [Semiring A]
    [TopologicalSpace A] (ρ : G →* GL n A) :
    Continuous ρ ↔ ∀ i j, Continuous fun g => (ρ g : Matrix n n A) i j :=
  ρ.continuous_iff_continuous_val.trans ⟨fun h i j => h.matrix_elem i j, continuous_matrix⟩

/-- **A continuous family of matrices with nonzero determinant is continuous into `GL n K`.**
Over a topological field `K` with continuous inversion, the inverse matrices
`(A x)⁻¹ = (det A x)⁻¹ • adj (A x)` depend continuously on `x` as well. -/
theorem Continuous.generalLinearGroup_mkOfDetNeZero {X n K : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [ContinuousInv₀ K] {A : X → Matrix n n K} (hA : Continuous A) (hdet : ∀ x, (A x).det ≠ 0) :
    Continuous fun x ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (A x) (hdet x) := by
  refine Units.continuous_iff.2 ⟨hA, ?_⟩
  simp only [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hA.matrix_det.inv₀ hdet).smul hA.matrix_adjugate

/-- **Change of scalars along a continuous ring homomorphism is continuous** `GL n R → GL n S`. This
is `Continuous.generalLinearGroup_map` without commutativity of `R` and `S`. -/
theorem Continuous.units_map_mapMatrix {n R S : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [TopologicalSpace R] [Semiring S] [TopologicalSpace S] {f : R →+* S} (hf : Continuous f) :
    Continuous (Units.map (f.mapMatrix (m := n)).toMonoidHom) :=
  Continuous.units_map _ ((continuous_id.matrix_map hf).congr fun M ↦ by simp)

/-- **Change of scalars along an inducing ring homomorphism is inducing** `GL n R → GL n S`. This is
`Topology.IsInducing.generalLinearGroup_map` without commutativity of `R` and `S`. -/
theorem Topology.IsInducing.units_map_mapMatrix {n R S : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [TopologicalSpace R] [Semiring S] [TopologicalSpace S] {f : R →+* S}
    (hf : IsInducing f) : IsInducing (Units.map (f.mapMatrix (m := n)).toMonoidHom) := by
  have hcoe : ⇑(f.mapMatrix (m := n)).toMonoidHom = fun M ↦ M.map f := funext fun M ↦ by simp
  refine IsInducing.units_map ?_
  rw [hcoe]
  exact hf.matrix_map

/-- If the range of `f` is discrete in `S`, then the image of `GL n R` in `GL n S` is discrete. -/
theorem RingHom.discreteTopology_range_generalLinearGroup_map {n R S : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [CommRing S] [TopologicalSpace S] (f : R →+* S)
    (hf : DiscreteTopology (Set.range f)) :
    DiscreteTopology (Matrix.GeneralLinearGroup.map (n := n) f).range := by
  have hmem (γ : (Matrix.GeneralLinearGroup.map (n := n) f).range) (i j : n) :
      (γ : GL n S) i j ∈ Set.range f := by
    obtain ⟨_, γ, rfl⟩ := γ
    exact ⟨γ i j, (Matrix.GeneralLinearGroup.map_apply f i j γ).symm⟩
  refine .of_continuous_injective
    (f := fun γ i j ↦ (⟨_, hmem γ i j⟩ : Set.range f)) ?_ fun γ δ h ↦ ?_
  · exact continuous_pi fun i ↦ continuous_pi fun j ↦
      ((Units.continuous_val.comp continuous_subtypeVal).matrix_elem i j).subtype_mk _
  · exact Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j ↦
      congrArg Subtype.val (congrFun (congrFun h i) j))

/-- **Change of scalars along an open embedding is an open embedding** `GL n R → GL n S`, for a
ring homomorphism `f : R →+* S` that is an open embedding. It is an embedding as `f` is one, and its
range, the invertible matrices whose entries and inverse entries lie in the range of `f`
(`Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective`), is open as that range is. -/
theorem Topology.IsOpenEmbedding.generalLinearGroup_map {n R S : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]
    {f : R →+* S} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (Matrix.GeneralLinearGroup.map (n := n) f) := by
  refine ⟨hf.isEmbedding.generalLinearGroup_map, ?_⟩
  have h : Set.range (Matrix.GeneralLinearGroup.map (n := n) f) =
      Units.val ⁻¹' (Set.range f).matrix ∩
        (fun g : GL n S ↦ ((g⁻¹ : GL n S) : Matrix n n S)) ⁻¹' (Set.range f).matrix := by
    ext g
    rw [← MonoidHom.coe_range, SetLike.mem_coe,
      Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective hf.injective]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_matrix, RingHom.mem_range,
      Set.mem_range]
  rw [h]
  exact (hf.isOpen_range.matrix.preimage Units.continuous_val).inter
    (hf.isOpen_range.matrix.preimage Units.continuous_coe_inv)

/-- Let `f : R →+* S` be a ring homomorphism to a topological ring that is an open embedding, for
instance the inclusion of an open valuation subring of a field. A subgroup of `GL n S` containing
the image of `GL n R` is open. -/
theorem Topology.IsOpenEmbedding.isOpen_of_range_generalLinearGroup_map_le {n R S : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] {f : R →+* S} (hf : IsOpenEmbedding f) {H : Subgroup (GL n S)}
    (h : (Matrix.GeneralLinearGroup.map f).range ≤ H) : IsOpen (H : Set (GL n S)) :=
  Subgroup.isOpen_mono h hf.generalLinearGroup_map.isOpen_range

/-- The kernel of reduction `GL n R → GL n (R ⧸ I)` modulo an open ideal `I` is open when
translations of `R` are continuous: it consists of the `g` with all entries of `g - 1` in `I`. -/
theorem IsOpen.generalLinearGroup_ker_map_quotientMk {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [TopologicalSpace R] [SeparatelyContinuousAdd R]
    {I : Ideal R} (hI : IsOpen (I : Set R)) :
    IsOpen ((Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker :
      Set (GL n R)) := by
  have h : ((Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker : Set (GL n R)) =
      (fun g : GL n R ↦ (g : Matrix n n R) - 1) ⁻¹' (I : Set R).matrix := by
    ext g
    simp only [SetLike.mem_coe, Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff,
      Set.mem_preimage, Set.mem_matrix, Matrix.sub_apply]
  rw [h]
  refine hI.matrix.preimage <| continuous_matrix fun i j ↦ ?_
  simp only [Matrix.sub_apply, sub_eq_add_neg]
  exact (Units.continuous_val.matrix_elem i j).add_const _

/-- Assembling an invertible matrix over `A × B` from its components, the inverse of
`TauCeti.prodEquivGL`, is continuous for the units topologies. -/
theorem TauCeti.continuous_prodEquivGL_symm {n A B : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [TopologicalSpace A] [Semiring B] [TopologicalSpace B] :
    Continuous (prodEquivGL n A B).symm := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩
  · simp only [Function.comp_apply, coe_prodEquivGL_symm_apply, Matrix.of_apply]
    exact ((Units.continuous_val.comp continuous_fst).matrix_elem i j).prodMk
      ((Units.continuous_val.comp continuous_snd).matrix_elem i j)
  · simp only [← map_inv, coe_prodEquivGL_symm_apply, Matrix.of_apply, Prod.fst_inv,
      Prod.snd_inv]
    exact ((Units.continuous_coe_inv.comp continuous_fst).matrix_elem i j).prodMk
      ((Units.continuous_coe_inv.comp continuous_snd).matrix_elem i j)

/-- Taking the two components of an invertible matrix over `A × B`, `TauCeti.prodEquivGL`, is
continuous for the units topologies. -/
theorem TauCeti.continuous_prodEquivGL {n A B : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [TopologicalSpace A] [Semiring B] [TopologicalSpace B] :
    Continuous (prodEquivGL n A B) :=
  ((Continuous.units_map_mapMatrix (f := RingHom.fst A B) continuous_fst).prodMk
    (Continuous.units_map_mapMatrix (f := RingHom.snd A B) continuous_snd)).congr fun w ↦
    Prod.ext (prodEquivGL_apply_fst w).symm (prodEquivGL_apply_snd w).symm

/-- Taking the two components of an invertible matrix over a product `R × S` of commutative rings,
`Matrix.GeneralLinearGroup.prodEquiv`, is continuous for the units topologies. -/
theorem Matrix.GeneralLinearGroup.continuous_prodEquiv {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S] :
    Continuous (prodEquiv n R S) :=
  ((Continuous.generalLinearGroup_map (f := RingHom.fst R S) continuous_fst).prodMk
    (Continuous.generalLinearGroup_map (f := RingHom.snd R S) continuous_snd)).congr
    fun m ↦ (prodEquiv_apply n R S m).symm

/-- Assembling an invertible matrix over a product `R × S` of commutative rings from its
components, the inverse of `Matrix.GeneralLinearGroup.prodEquiv`, is continuous for the units
topologies. -/
theorem Matrix.GeneralLinearGroup.continuous_prodEquiv_symm {n R S : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S] :
    Continuous (prodEquiv n R S).symm :=
  TauCeti.continuous_prodEquivGL_symm.congr fun p ↦ Units.ext <| by
    ext i j <;> simp

/-- Taking the components of an invertible matrix over a product `Π i, R i` of commutative rings,
`Matrix.GeneralLinearGroup.piEquiv`, is continuous for the units topologies. -/
theorem Matrix.GeneralLinearGroup.continuous_piEquiv {n ι : Type*} [Fintype n] [DecidableEq n]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, TopologicalSpace (R i)] :
    Continuous (piEquiv (n := n) R) :=
  (continuous_pi fun i ↦ Continuous.generalLinearGroup_map (_root_.continuous_apply i)).congr
    fun g ↦ funext fun i ↦ (piEquiv_apply_eq_map_eval R g i).symm

/-- Assembling an invertible matrix over a product `Π i, R i` of commutative rings from its
components, the inverse of `Matrix.GeneralLinearGroup.piEquiv`, is continuous for the units
topologies. -/
theorem Matrix.GeneralLinearGroup.continuous_piEquiv_symm {n ι : Type*} [Fintype n]
    [DecidableEq n] (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, TopologicalSpace (R i)] :
    Continuous (piEquiv (n := n) R).symm := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun j k ↦ continuous_pi fun i ↦ ?_,
    continuous_matrix fun j k ↦ continuous_pi fun i ↦ ?_⟩
  · simpa using (Units.continuous_val.comp (_root_.continuous_apply i)).matrix_elem j k
  · simpa [← map_inv] using (Units.continuous_coe_inv.comp
      (_root_.continuous_apply (A := fun i ↦ GL n (R i)) i)).matrix_elem j k

namespace Matrix.GeneralLinearGroup

variable {K A ι n : Type*} {R : ι → Type*} [CommSemiring K] [CommRing A] [TopologicalSpace A]
  [Algebra K A] [∀ i, CommRing (R i)] [∀ i, TopologicalSpace (R i)] [∀ i, Algebra K (R i)]
  [Fintype n] [DecidableEq n]

/-- Change of scalars along a ring isomorphism `f` that is continuous,
`Matrix.GeneralLinearGroup.mapEquiv n f`, is continuous for the units topologies. -/
theorem continuous_mapEquiv {R S : Type*} [CommRing R] [TopologicalSpace R] [CommRing S]
    [TopologicalSpace S] (f : R ≃+* S) (hf : Continuous f) : Continuous (mapEquiv n f) :=
  (Continuous.generalLinearGroup_map (n := n) hf).congr fun g ↦
    (DFunLike.congr_fun (toMonoidHom_mapEquiv n f) g).symm

section MapContinuousMulEquiv

variable {R S : Type*} [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]

variable (n) in
/-- **Change of scalars along a bicontinuous ring isomorphism** `f : R ≃+* S`, as an isomorphism of
topological groups `GL n R ≃ₜ* GL n S`. This is `Matrix.GeneralLinearGroup.mapEquiv` as a
`ContinuousMulEquiv`. -/
def mapContinuousMulEquiv (f : R ≃+* S) (hf : Continuous f) (hf' : Continuous f.symm) :
    GL n R ≃ₜ* GL n S where
  toMulEquiv := mapEquiv n f
  continuous_toFun := continuous_mapEquiv f hf
  continuous_invFun := continuous_mapEquiv f.symm hf'

/-- As a map, `mapContinuousMulEquiv n f` applies `f` entrywise. -/
@[simp]
theorem mapContinuousMulEquiv_apply (f : R ≃+* S) (hf : Continuous f) (hf' : Continuous f.symm)
    (g : GL n R) : mapContinuousMulEquiv n f hf hf' g = map (f : R →+* S) g :=
  DFunLike.congr_fun (toMonoidHom_mapEquiv n f) g

/-- The inverse of change of scalars along `f` is change of scalars along `f.symm`. -/
@[simp]
theorem mapContinuousMulEquiv_symm (f : R ≃+* S) (hf : Continuous f) (hf' : Continuous f.symm) :
    (mapContinuousMulEquiv n f hf hf').symm = mapContinuousMulEquiv n f.symm hf' hf :=
  (rfl)

end MapContinuousMulEquiv

/-- **A splitting of the coefficients splits the general linear group topologically.** A
continuous `K`-algebra isomorphism `e : A ≃A[K] (∀ i, R i)` induces an isomorphism of topological
groups `GL n A ≃ₜ* (∀ i, GL n (R i))`, whose coordinate `i` changes scalars along the coordinate
`i` of `e`. -/
noncomputable def piContinuousMulEquiv (e : A ≃A[K] (∀ i, R i)) :
    GL n A ≃ₜ* (∀ i, GL n (R i)) where
  toMulEquiv := (mapEquiv n (e : A ≃ₐ[K] (∀ i, R i)).toRingEquiv).trans (piEquiv R)
  continuous_toFun := (continuous_piEquiv _).comp (continuous_mapEquiv _ e.continuous)
  continuous_invFun := (continuous_mapEquiv _ e.symm.continuous).comp (continuous_piEquiv_symm R)

/-- As a group isomorphism, `piContinuousMulEquiv` is `mapEquiv` followed by `piEquiv`. -/
@[simp]
theorem toMulEquiv_piContinuousMulEquiv (e : A ≃A[K] (∀ i, R i)) :
    (piContinuousMulEquiv (n := n) e : GL n A ≃* (∀ i, GL n (R i))) =
      (mapEquiv n (e : A ≃ₐ[K] (∀ i, R i)).toRingEquiv).trans (piEquiv R) :=
  (rfl)

/-- The coordinate `i` of `piContinuousMulEquiv e g` is `g` with scalars changed along the
coordinate `i` of `e`. -/
@[simp]
theorem piContinuousMulEquiv_apply (e : A ≃A[K] (∀ i, R i)) (g : GL n A) (i : ι) :
    piContinuousMulEquiv e g i = map ((Pi.evalRingHom R i).comp (e : A →+* (∀ i, R i))) g :=
  piEquiv_mapEquiv_apply_eq_map _ _ g i

/-- The determinant of the coordinate `i` of `piContinuousMulEquiv e g` is the coordinate `i` of
`e (det g)`. -/
theorem val_det_piContinuousMulEquiv_apply (e : A ≃A[K] (∀ i, R i)) (g : GL n A) (i : ι) :
    (det (piContinuousMulEquiv e g i) : R i) = e (det g : A) i := by
  simp [Matrix.GeneralLinearGroup.map_det]

/-- The inverse of `piContinuousMulEquiv e` reassembles a family over `∀ i, R i` and changes
scalars back along `e.symm`. -/
@[simp]
theorem piContinuousMulEquiv_symm_apply (e : A ≃A[K] (∀ i, R i)) (g : ∀ i, GL n (R i)) :
    (piContinuousMulEquiv e).symm g =
      mapEquiv n (e : A ≃ₐ[K] (∀ i, R i)).toRingEquiv.symm ((piEquiv R).symm g) :=
  (rfl)

end Matrix.GeneralLinearGroup

/-- **Retracts of continuous families of invertible matrices are continuous.** If `Q * P = 1` and
`R x * P = P * r x` for every `x`, then `r x = Q * R x * P` and, multiplying by the inverses,
`(r x)⁻¹ = Q * (R x)⁻¹ * P`; so `r` is continuous for the units topology when `R` is. -/
theorem Matrix.GeneralLinearGroup.continuous_of_mul_eq_one_of_mul_eq_mul {X m n K : Type*}
    [TopologicalSpace X] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Semiring K]
    [TopologicalSpace K] [IsTopologicalSemiring K] {R : X → GL n K} {r : X → GL m K}
    {P : Matrix n m K} {Q : Matrix m n K} (hQP : Q * P = 1)
    (hRP : ∀ x, (R x : Matrix n n K) * P = P * (r x : Matrix m m K)) (hR : Continuous R) :
    Continuous r := by
  have key {A : X → Matrix n n K} {B : X → Matrix m m K} (h : ∀ x, A x * P = P * B x)
      (hA : Continuous A) : Continuous B := by
    have hB : B = fun x ↦ Q * A x * P := funext fun x ↦ by
      rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
    rw [hB]
    exact (continuous_const.matrix_mul hA).matrix_mul continuous_const
  have hinv (x : X) : (((R x)⁻¹ : GL n K) : Matrix n n K) * P =
      P * (((r x)⁻¹ : GL m K) : Matrix m m K) :=
    calc (((R x)⁻¹ : GL n K) : Matrix n n K) * P
        = (((R x)⁻¹ : GL n K) : Matrix n n K) * (P * (r x : Matrix m m K)) *
            (((r x)⁻¹ : GL m K) : Matrix m m K) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = P * (((r x)⁻¹ : GL m K) : Matrix m m K) := by
          rw [← hRP, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  exact Units.continuous_iff.2
    ⟨key hRP (Units.continuous_val.comp hR), key hinv (Units.continuous_coe_inv.comp hR)⟩

/-- The tuple of the entries of an invertible matrix and of its inverse,
`Matrix.GeneralLinearGroup.entriesAndInv`, is continuous for the units topology. -/
@[fun_prop]
theorem Matrix.GeneralLinearGroup.continuous_entriesAndInv {n A : Type*} [Fintype n]
    [DecidableEq n] [Semiring A] [TopologicalSpace A] :
    Continuous (entriesAndInv : GL n A → (n × n) ⊕ (n × n) → A) := by
  refine continuous_pi ?_
  rintro (p | p)
  · simpa only [entriesAndInv_inl] using Units.continuous_val.matrix_elem p.1 p.2
  · simpa only [entriesAndInv_inr] using Units.continuous_coe_inv.matrix_elem p.1 p.2

/-- If the square matrices over `S` have open units (`IsOpenUnits`: the units are open and inversion
is continuous on them), which holds for a commutative topological ring `S` with open units, then the
map sending an invertible matrix to its `i`-th row is open. -/
theorem Matrix.GeneralLinearGroup.isOpenMap_row {m S : Type*} [Fintype m] [DecidableEq m]
    [Semiring S] [TopologicalSpace S] [IsOpenUnits (Matrix m m S)] (i : m) :
    IsOpenMap fun g : GL m S ↦ g.val.row i :=
  (isOpenMap_eval i).comp (IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix m m S)).isOpenMap

namespace Matrix.GeneralLinearGroup

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (A : Type*) [CommRing A] [TopologicalSpace A]

/-- Reindexing rows and columns along an equivalence `e : m ≃ n` is an isomorphism of topological
groups `GL m A ≃ₜ* GL n A` for the units topologies: the continuous version of
`Matrix.GeneralLinearGroup.reindex`. -/
def reindexContinuousMulEquiv (e : m ≃ n) : GL m A ≃ₜ* GL n A where
  toMulEquiv := reindex A e
  continuous_toFun := Continuous.units_map (reindexRingEquiv A e).toMonoidHom
    (continuous_id.matrix_reindex e e)
  continuous_invFun := Continuous.units_map (reindexRingEquiv A e.symm).toMonoidHom
    (continuous_id.matrix_reindex e.symm e.symm)

variable {A}

/-- As a map, `reindexContinuousMulEquiv A e` is `Matrix.GeneralLinearGroup.reindex A e`. -/
@[simp]
theorem reindexContinuousMulEquiv_apply (e : m ≃ n) (g : GL m A) :
    reindexContinuousMulEquiv A e g = reindex A e g := by
  rfl

/-- The inverse of reindexing along `e` is reindexing along `e.symm`. -/
@[simp]
theorem symm_reindexContinuousMulEquiv (e : m ≃ n) :
    (reindexContinuousMulEquiv A e).symm = reindexContinuousMulEquiv A e.symm :=
  ContinuousMulEquiv.ext fun _ ↦ by rfl

/-- As a map, `reindexContinuousMulEquiv A e` is `Equiv.reindexGL e A`. -/
theorem coe_reindexContinuousMulEquiv (e : m ≃ n) :
    ⇑(reindexContinuousMulEquiv A e) = e.reindexGL A :=
  funext fun g ↦ Units.ext <| by simp

section Transpose

variable (n)

/-- Transposing an invertible matrix is continuous for the units topology: its matrix is `gᵀ` and
its inverse matrix is `(g⁻¹)ᵀ`. -/
theorem continuous_unop_transposeMulEquiv :
    Continuous fun g : GL n A ↦ (transposeMulEquiv n g).unop := by
  refine Units.continuous_iff.2 ⟨Units.continuous_val.matrix_transpose, ?_⟩
  simp only [← MulOpposite.unop_inv, ← map_inv, coe_unop_transposeMulEquiv]
  exact Units.continuous_coe_inv.matrix_transpose

/-- **Transpose as an isomorphism of topological groups** `GL n A ≃ₜ* (GL n A)ᵐᵒᵖ`, for the
units topology: the continuous version of `Matrix.GeneralLinearGroup.transposeMulEquiv`. Since
`(g h)ᵀ = hᵀ gᵀ`, transpose is an anti-automorphism of `GL n A`, hence an isomorphism onto the
opposite group. -/
def transposeContinuousMulEquiv : GL n A ≃ₜ* (GL n A)ᵐᵒᵖ where
  toMulEquiv := transposeMulEquiv n
  continuous_toFun := MulOpposite.continuous_op.comp (continuous_unop_transposeMulEquiv n)
  continuous_invFun := (continuous_unop_transposeMulEquiv n).comp MulOpposite.continuous_unop

/-- As a map, `transposeContinuousMulEquiv n` is `Matrix.GeneralLinearGroup.transposeMulEquiv n`. -/
@[simp]
theorem transposeContinuousMulEquiv_apply (g : GL n A) :
    transposeContinuousMulEquiv n g = transposeMulEquiv n g := by
  rfl

/-- The inverse of `transposeContinuousMulEquiv n` is the inverse of
`Matrix.GeneralLinearGroup.transposeMulEquiv n`, transpose again. -/
@[simp]
theorem transposeContinuousMulEquiv_symm_apply (g : (GL n A)ᵐᵒᵖ) :
    (transposeContinuousMulEquiv n).symm g = (transposeMulEquiv n).symm g := by
  rfl

end Transpose

/-- **Retract transfer of eventual triviality near `1`.** If `φ : G' →* G` is an open map,
`S ∈ 𝓝 1`, `P' * P = 1`, `r' g * P = P * r (φ g)` on `S`, and `r'` is eventually `1` on `H'` near
`1` where `φ g ∈ H → g ∈ H'`, then `r` is eventually `1` on `H` near `1`. -/
theorem eventually_eq_one_of_retract {R G G' m m' : Type*} [Semiring R]
    [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    [MulOne G] [MulOne G'] [TopologicalSpace G] [TopologicalSpace G']
    {φ : G' →* G} (hφ_open : IsOpenMap φ)
    {r : G →* (Matrix m m R)ˣ} {r' : G' →* (Matrix m' m' R)ˣ}
    {P : Matrix m' m R} {P' : Matrix m m' R}
    (hP : P' * P = 1) {S : Set G'} (hS : S ∈ nhds (1 : G'))
    (hcomm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val)
    {H : Set G} {H' : Set G'} (hH : ∀ g : G', φ g ∈ H → g ∈ H')
    (hr' : ∀ᶠ g in nhds (1 : G'), g ∈ H' → r' g = 1) :
    ∀ᶠ s in nhds (1 : G), s ∈ H → r s = 1 := by
  have hmem : φ '' (S ∩ {g | g ∈ H' → r' g = 1}) ∈ nhds (1 : G) := by
    simpa only [map_one] using hφ_open.image_mem_nhds (Filter.inter_mem hS hr')
  refine Filter.mem_of_superset hmem ?_
  rintro s ⟨g, ⟨hgS, hrg⟩, rfl⟩ hsH
  have h1 : (r' g).val = 1 := by rw [hrg (hH g hsH), Units.val_one]
  refine Units.ext <| Matrix.mul_right_injective_of_mul_eq_one hP ?_
  dsimp only
  rw [← hcomm g hgS, h1, Matrix.one_mul, Units.val_one, Matrix.mul_one]

end Matrix.GeneralLinearGroup

namespace Equiv

open Matrix.GeneralLinearGroup

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {e : n ≃ p} {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Reindexing along `e` is continuous: it is the underlying map of
`Matrix.GeneralLinearGroup.reindexContinuousMulEquiv`. -/
theorem continuous_reindexGL : Continuous (e.reindexGL R : GL n R →* GL p R) := by
  rw [MonoidHom.coe_ofClass, ← coe_reindexContinuousMulEquiv]
  exact (reindexContinuousMulEquiv R e).continuous

/-- The reindexed image of a closed subgroup is closed. -/
theorem isClosed_map_reindexGL {H : Subgroup (GL n R)} (hH : IsClosed (H : Set (GL n R))) :
    IsClosed ((H.map (e.reindexGL R : GL n R →* GL p R) : Subgroup (GL p R)) : Set (GL p R)) := by
  rw [Subgroup.coe_map, MonoidHom.coe_ofClass, ← coe_reindexContinuousMulEquiv]
  exact (reindexContinuousMulEquiv R e).toHomeomorph.isClosedMap _ hH

end Equiv
