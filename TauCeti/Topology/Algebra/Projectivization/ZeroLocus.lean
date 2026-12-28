/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.LinearAlgebra.Matrix.Rank.Closed
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule
public import TauCeti.Topology.Algebra.Projectivization

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Update

/-!
# Projective zero loci and their incidence variety are closed

Complex projective space `ℙ ℂ (Fin N → ℂ)` with its quotient topology is compact and Hausdorff.
The zero locus `complexProjectiveZeroLocus p` of any family of polynomials is closed in it, hence
compact.

For a family of degrees `d : ι → ℕ`, the coefficient space `∀ i, homogeneousSubmodule (Fin N) ℂ
(d i)` parametrizes all families of homogeneous equations of these degrees, the zero equations
included. The incidence variety `complexProjectiveIncidence N d` is the set of pairs `(c, L)` of
such a family and a point of its zero locus, so that its fibre over `c` is the zero locus of the
equations `c i`. It is closed in the product of the coefficient space with projective space.
Since projective space is compact, the projection of the incidence variety to the coefficient
space is a proper map; in particular it maps closed subsets to closed subsets.

For a fixed family of homogeneous equations, the points of projective space at which the
cone Jacobian is surjective form an open set, by lower semicontinuity of the rank, so the points of
the zero locus where the Jacobian test fails form a closed set.

The locus `complexProjectiveBadRankLocus N d` of incidence points where the cone Jacobian of
the equations does not have full rank is closed as well, by lower semicontinuity of the rank.
Its projection is therefore closed, and its complement, the set of coefficients all of whose
zero-locus points have full Jacobian rank, is open. This open set is the parameter space for
families of zero loci cut out by equations of full Jacobian rank everywhere.

For homogeneous equations, the standard affine chart where coordinate `i` is nonzero restricts to
a homeomorphism from the part of the zero locus outside the hyperplane `{x_i = 0}` onto the
affine zero locus of the dehomogenized equations.
Any hyperplane `{ℓ = 0}` is carried onto a coordinate hyperplane by a linear automorphism of
`ℂⁿ⁺¹`.

## Main definitions

* `TauCeti.complexProjectiveIncidence N d`: the incidence variety of pairs `(c, L)` of a family
  `c` of homogeneous equations of degrees `d` in `N` variables and a point `L` of its zero locus.
* `TauCeti.complexProjectiveBadRankLocus N d`: the points of the incidence variety where the
  cone Jacobian of the equations is not surjective.
* `TauCeti.ComplexProjectiveFamily.fullRankParameters N d`: the open set of coefficients
  outside the projection of the bad-rank locus.

## Main results

* `TauCeti.isClosed_complexProjectiveZeroLocus`, `TauCeti.isCompact_complexProjectiveZeroLocus`:
  zero loci are closed and compact.
* `TauCeti.mk_preimage_complexProjectiveIncidence`: the fibre of the incidence variety over `c`
  is the zero locus of `c`.
* `TauCeti.isClosed_complexProjectiveIncidence`: the incidence variety is closed.
* `TauCeti.isProperMap_complexProjectiveIncidence_fst`: its projection to the coefficient space
  is proper.
* `TauCeti.isOpen_setOfPred_mulVec_surjective_jacobiMatrixAt_rep`: the points at which the cone
  Jacobian of a fixed family is surjective form an open set.
* `TauCeti.isClosed_complexProjectiveBadRankLocus`: the bad-rank locus is closed.
* `TauCeti.isOpen_setOfPred_forall_mulVec_surjective_jacobiMatrixAt`: the coefficients whose cone
  Jacobian has full rank at every nonzero common zero form an open set.
* `TauCeti.complexProjectiveZeroLocusAffineOpenHomeomorph`: the affine chart identifies the part
  of a homogeneous zero locus outside a coordinate hyperplane with the affine zero locus of the
  dehomogenized equations.
* `TauCeti.exists_mapProjectivization_notMem_affineOpen_iff`: a linear automorphism carries any
  hyperplane `{ℓ = 0}` onto a coordinate hyperplane.

## References

* J. Harris, *Algebraic Geometry: A First Course*, Lecture 14, for the projective Jacobian
  criterion and the incidence correspondence of hypersurfaces.
-/

public section

open MvPolynomial Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {N : ℕ} {ι : Type*}

/-! ### Zero loci are closed -/

/-- The common zero locus of any family of polynomials is closed in complex projective space. -/
theorem isClosed_complexProjectiveZeroLocus (p : ι → MvPolynomial (Fin N) ℂ) :
    IsClosed (complexProjectiveZeroLocus p) := by
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage]
  have h : Projectivization.mk' ℂ ⁻¹' complexProjectiveZeroLocus p =
      ⋂ i, ⋂ c : ℂ, {v : {v : Fin N → ℂ // v ≠ 0} | eval (c • v.val) (p i) = 0} := by
    ext v
    simp only [Set.mem_preimage, Projectivization.mk'_eq_mk,
      complexProjectiveZeroLocus_mk_iff_forall_smul, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun c ↦ isClosed_eq
    ((continuous_eval (p i)).comp ((continuous_const_smul c).comp continuous_subtypeVal))
    continuous_const

/-- The common zero locus of any family of polynomials is compact. -/
theorem isCompact_complexProjectiveZeroLocus (p : ι → MvPolynomial (Fin N) ℂ) :
    IsCompact (complexProjectiveZeroLocus p) :=
  (isClosed_complexProjectiveZeroLocus p).isCompact

/-- The zero locus, with the subspace topology, is a compact space. -/
instance (p : ι → MvPolynomial (Fin N) ℂ) : CompactSpace (complexProjectiveZeroLocus p) :=
  isCompact_iff_compactSpace.mp (isCompact_complexProjectiveZeroLocus p)

/-! ### The incidence variety -/

variable (N) in
/-- The **incidence variety** of homogeneous equations of degrees `d` in `N` variables: the pairs
`(c, L)` of a family `c` in the coefficient space `∀ i, homogeneousSubmodule (Fin N) ℂ (d i)` and a
point `L` of complex projective space at which every equation `c i` vanishes. -/
def complexProjectiveIncidence (d : ι → ℕ) :
    Set ((∀ i, homogeneousSubmodule (Fin N) ℂ (d i)) × ℙ ℂ (Fin N → ℂ)) :=
  {x | x.2 ∈ complexProjectiveZeroLocus fun i ↦ (x.1 i : MvPolynomial (Fin N) ℂ)}

variable {d : ι → ℕ}

/-- Membership in the incidence variety unfolds to membership of the point in the zero locus of
the equations. -/
@[simp]
theorem mem_complexProjectiveIncidence
    {x : (∀ i, homogeneousSubmodule (Fin N) ℂ (d i)) × ℙ ℂ (Fin N → ℂ)} :
    x ∈ complexProjectiveIncidence N d ↔
      x.2 ∈ complexProjectiveZeroLocus fun i ↦ (x.1 i : MvPolynomial (Fin N) ℂ) :=
  Iff.rfl

/-- The fibre of the incidence variety over a family of equations `c` is its zero locus. -/
@[simp]
theorem mk_preimage_complexProjectiveIncidence (c : ∀ i, homogeneousSubmodule (Fin N) ℂ (d i)) :
    Prod.mk c ⁻¹' complexProjectiveIncidence N d =
      complexProjectiveZeroLocus fun i ↦ (c i : MvPolynomial (Fin N) ℂ) :=
  (rfl)

/-- A pair `(c, [v])` lies in the incidence variety exactly when every equation `c i` vanishes at
the representative `v`. -/
theorem mk_mem_complexProjectiveIncidence_iff (c : ∀ i, homogeneousSubmodule (Fin N) ℂ (d i))
    (v : Fin N → ℂ) (hv : v ≠ 0) :
    (c, Projectivization.mk ℂ v hv) ∈ complexProjectiveIncidence N d ↔
      ∀ i, eval v (c i : MvPolynomial (Fin N) ℂ) = 0 :=
  complexProjectiveZeroLocus_mk_iff (fun i ↦ (mem_homogeneousSubmodule _ _).mp (c i).property) v hv

/-- The incidence variety is closed in the product of the coefficient space with projective
space. -/
theorem isClosed_complexProjectiveIncidence (d : ι → ℕ) :
    IsClosed (complexProjectiveIncidence N d) := by
  rw [← (IsOpenQuotientMap.id.prodMap
    Projectivization.isOpenQuotientMap_mk').isQuotientMap.isClosed_preimage]
  convert (isClosed_setOfPred_forall_eval_eq_zero_homogeneousSubmodule
    (σ := Fin N) (R := ℂ) d).preimage
      (continuous_fst.prodMk (continuous_subtypeVal.comp' continuous_snd)) using 1
  ext ⟨c, v⟩
  simp only [Set.mem_preimage, Prod.map_apply, id_eq, Projectivization.mk'_eq_mk,
    mk_mem_complexProjectiveIncidence_iff, Set.mem_ofPred_eq]

/-- **The incidence projection is proper.** Projecting the incidence variety to the coefficient
space is a proper map, since projective space is compact. In particular the image of every
closed subset of the incidence variety is closed. -/
theorem isProperMap_complexProjectiveIncidence_fst (d : ι → ℕ) :
    IsProperMap fun x : complexProjectiveIncidence N d ↦ x.val.1 :=
  isProperMap_fst_of_compactSpace.restrict (isClosed_complexProjectiveIncidence d)

/-! ### Full rank at a point -/

/-- **Full rank is an open condition on the point.** For a family of homogeneous
equations, the points of projective space at which the cone Jacobian is surjective form an open
set. In particular, the points of the zero locus where the cone Jacobian is not surjective form a
closed set. -/
theorem isOpen_setOfPred_mulVec_surjective_jacobiMatrixAt_rep
    {p : ι → MvPolynomial (Fin N) ℂ} {d : ι → ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) :
    IsOpen {L : ℙ ℂ (Fin N → ℂ) | (jacobiMatrixAt p L.rep).mulVec.Surjective} := by
  rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
  have hJ : Continuous fun v : {v : Fin N → ℂ // v ≠ 0} ↦ jacobiMatrixAt p v.val :=
    continuous_matrix fun i j ↦ by
      simpa only [jacobiMatrixAt_apply, Function.comp_def] using
        (continuous_eval _).comp continuous_subtypeVal
  convert Matrix.isOpen_setOfPred_mulVec_surjective.preimage hJ using 1
  ext v
  simp only [Set.mem_preimage, Projectivization.mk'_eq_mk, Set.mem_ofPred_eq]
  exact mulVec_surjective_jacobiMatrixAt_iff_of_mk_eq_mk hp (Projectivization.rep_ne_zero _)
      v.property
    (Projectivization.mk_rep _)

/-! ### The bad-rank locus -/

variable (N) in
/-- The **bad-rank locus** of the incidence variety: the pairs `(c, L)` in the incidence variety
at which the cone Jacobian of the equations `c i`, evaluated at a representative of `L`, is not
surjective. By `mk_mem_complexProjectiveBadRankLocus_iff` this does not depend on the chosen
representative. -/
def complexProjectiveBadRankLocus (d : ι → ℕ) :
    Set ((∀ i, homogeneousSubmodule (Fin N) ℂ (d i)) × ℙ ℂ (Fin N → ℂ)) :=
  {x | x ∈ complexProjectiveIncidence N d ∧
    ¬(jacobiMatrixAt (fun i ↦ (x.1 i : MvPolynomial (Fin N) ℂ)) x.2.rep).mulVec.Surjective}

/-- Membership in the bad-rank locus unfolds to membership in the incidence variety and failure
of surjectivity of the cone Jacobian at the chosen representative. -/
theorem mem_complexProjectiveBadRankLocus
    {x : (∀ i, homogeneousSubmodule (Fin N) ℂ (d i)) × ℙ ℂ (Fin N → ℂ)} :
    x ∈ complexProjectiveBadRankLocus N d ↔ x ∈ complexProjectiveIncidence N d ∧
      ¬(jacobiMatrixAt (fun i ↦ (x.1 i : MvPolynomial (Fin N) ℂ)) x.2.rep).mulVec.Surjective :=
  Iff.rfl

/-- The bad-rank locus is contained in the incidence variety. -/
theorem complexProjectiveBadRankLocus_subset (d : ι → ℕ) :
    complexProjectiveBadRankLocus N d ⊆ complexProjectiveIncidence N d :=
  fun _ hx ↦ hx.1

/-- A pair `(c, [v])` lies in the bad-rank locus exactly when every equation `c i` vanishes at
`v` and the cone Jacobian of the equations at `v` is not surjective, for any representative
`v`. -/
theorem mk_mem_complexProjectiveBadRankLocus_iff
    (c : ∀ i, homogeneousSubmodule (Fin N) ℂ (d i)) (v : Fin N → ℂ) (hv : v ≠ 0) :
    (c, Projectivization.mk ℂ v hv) ∈ complexProjectiveBadRankLocus N d ↔
      (∀ i, eval v (c i : MvPolynomial (Fin N) ℂ) = 0) ∧
        ¬(jacobiMatrixAt (fun i ↦ (c i : MvPolynomial (Fin N) ℂ)) v).mulVec.Surjective := by
  rw [mem_complexProjectiveBadRankLocus, mk_mem_complexProjectiveIncidence_iff,
    mulVec_surjective_jacobiMatrixAt_iff_of_mk_eq_mk
      (fun i ↦ (mem_homogeneousSubmodule _ _).mp (c i).property) (Projectivization.rep_ne_zero _) hv
      (Projectivization.mk_rep _)]

/-- The bad-rank locus is closed: the cone Jacobian depends continuously on the coefficients and
the point, and full rank is an open condition. -/
theorem isClosed_complexProjectiveBadRankLocus (d : ι → ℕ) :
    IsClosed (complexProjectiveBadRankLocus N d) := by
  rw [← (IsOpenQuotientMap.id.prodMap
    Projectivization.isOpenQuotientMap_mk').isQuotientMap.isClosed_preimage]
  have hJ : Continuous fun x : (∀ i, homogeneousSubmodule (Fin N) ℂ (d i)) ×
      {v : Fin N → ℂ // v ≠ 0} ↦ jacobiMatrixAt (fun i ↦ (x.1 i : MvPolynomial (Fin N) ℂ)) x.2.val
          :=
    (continuous_jacobiMatrixAt_homogeneousSubmodule d).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  convert ((isClosed_complexProjectiveIncidence d).preimage
      (continuous_id.prodMap Projectivization.isOpenQuotientMap_mk'.continuous)).inter
    (Matrix.isOpen_setOfPred_mulVec_surjective.preimage hJ).isClosed_compl using 1
  ext ⟨c, v⟩
  simp only [Set.mem_preimage, Prod.map_apply, id_eq, Projectivization.mk'_eq_mk,
    mk_mem_complexProjectiveBadRankLocus_iff, mk_mem_complexProjectiveIncidence_iff,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]

/-- The projection of the bad-rank locus to the coefficient space is closed. -/
theorem isClosed_image_fst_complexProjectiveBadRankLocus (d : ι → ℕ) :
    IsClosed (Prod.fst '' complexProjectiveBadRankLocus N d) :=
  isClosedMap_fst_of_compactSpace _ (isClosed_complexProjectiveBadRankLocus d)

namespace ComplexProjectiveFamily

/-- The open set of systems whose cone Jacobian is onto at every projective zero. -/
def fullRankParameters (N : ℕ) (d : ι → ℕ) :
    TopologicalSpace.Opens (∀ k, homogeneousSubmodule (Fin N) ℂ (d k)) :=
  ⟨(Prod.fst '' complexProjectiveBadRankLocus N d)ᶜ,
    (isClosed_image_fst_complexProjectiveBadRankLocus d).isOpen_compl⟩

/-- The full-rank parameters are the complement of the projection of the bad-rank locus. -/
theorem coe_fullRankParameters (N : ℕ) (d : ι → ℕ) :
    (fullRankParameters N d : Set (∀ k, homogeneousSubmodule (Fin N) ℂ (d k))) =
      (Prod.fst '' complexProjectiveBadRankLocus N d)ᶜ :=
  (rfl)

/-- Full rank can be checked at the chosen representative of each projective zero. -/
@[simp]
theorem mem_fullRankParameters_iff
    {p : ∀ k, homogeneousSubmodule (Fin N) ℂ (d k)} :
    p ∈ fullRankParameters N d ↔
      ∀ L ∈ complexProjectiveZeroLocus (fun k ↦ (p k : MvPolynomial (Fin N) ℂ)),
        Function.Surjective (jacobiMatrixAt (fun k ↦ (p k : MvPolynomial (Fin N) ℂ))
          L.rep).mulVec := by
  simp only [fullRankParameters, TopologicalSpace.Opens.mem_mk, Set.mem_compl_iff,
    Set.mem_image, Prod.exists, mem_complexProjectiveBadRankLocus,
    mem_complexProjectiveIncidence]
  grind

/-- A system has full rank exactly when its cone Jacobian is surjective at every
nonzero common zero of the equations. -/
theorem mem_fullRankParameters_iff_forall_ne_zero
    {p : ∀ k, homogeneousSubmodule (Fin N) ℂ (d k)} :
    p ∈ fullRankParameters N d ↔ ∀ v : Fin N → ℂ, v ≠ 0 →
      (∀ k, eval v (p k : MvPolynomial (Fin N) ℂ) = 0) →
        (jacobiMatrixAt (fun k ↦ (p k : MvPolynomial (Fin N) ℂ)) v).mulVec.Surjective := by
  rw [← SetLike.mem_coe, coe_fullRankParameters, Set.mem_compl_iff]
  constructor
  · intro h v hv hz
    exact not_not.mp fun hS ↦ h ⟨(p, Projectivization.mk ℂ v hv),
      (mk_mem_complexProjectiveBadRankLocus_iff p v hv).2 ⟨hz, hS⟩, rfl⟩
  · rintro h ⟨⟨c, L⟩, hL, rfl⟩
    rw [← L.mk_rep, mk_mem_complexProjectiveBadRankLocus_iff] at hL
    exact hL.2 (h _ L.rep_ne_zero hL.1)

end ComplexProjectiveFamily

/-- **Full rank is an open condition on the equations.** The families `c` of homogeneous
equations of degrees `d` whose cone Jacobian is surjective at every nonzero common zero form an
open subset of the coefficient space. -/
theorem isOpen_setOfPred_forall_mulVec_surjective_jacobiMatrixAt (d : ι → ℕ) :
    IsOpen {c : ∀ i, homogeneousSubmodule (Fin N) ℂ (d i) | ∀ v : Fin N → ℂ, v ≠ 0 →
      (∀ i, eval v (c i : MvPolynomial (Fin N) ℂ) = 0) →
        (jacobiMatrixAt (fun i ↦ (c i : MvPolynomial (Fin N) ℂ)) v).mulVec.Surjective} := by
  convert (ComplexProjectiveFamily.fullRankParameters N d).isOpen using 1
  ext c
  exact ComplexProjectiveFamily.mem_fullRankParameters_iff_forall_ne_zero.symm

/-! ### The affine part of a zero locus -/

section AffineChart

variable {n : ℕ} {p : ι → MvPolynomial (Fin (n + 1)) ℂ}

/-- The standard affine chart where coordinate `i` is nonzero maps the part of a homogeneous zero
locus in that chart onto the affine zero locus of the dehomogenized equations. -/
theorem image_affineChart_complexProjectiveZeroLocus_inter_affineOpen
    (hp : ∀ k, (p k).IsHomogeneous (d k)) (i : Fin (n + 1)) :
    Projectivization.affineChart i '' (complexProjectiveZeroLocus p ∩
        Projectivization.affineOpen i) = affineZeroLocus fun k ↦ dehomogenize i (p k) := by
  ext z
  constructor
  · rintro ⟨L, ⟨hL, hLi⟩, rfl⟩
    exact mem_affineZeroLocus.2 ((mem_complexProjectiveZeroLocus_iff_eval_affineChart hp hLi).1 hL)
  · intro hz
    refine ⟨(Projectivization.affineChart i).symm z, ⟨?_, ?_⟩,
      (Projectivization.affineChart i).right_inv (by simp)⟩
    · rw [Projectivization.affineChart_symm_apply]
      exact (complexProjectiveZeroLocus_mk_insertNth_iff hp i z).2 (mem_affineZeroLocus.1 hz)
    · rw [← Projectivization.affineChart_source]
      exact (Projectivization.affineChart i).map_target (by simp)

/-- **The affine part of a projective zero locus.** The standard affine chart where coordinate `i`
is nonzero restricts to a homeomorphism from the part of a homogeneous zero locus outside the
hyperplane `{x_i = 0}` onto the affine zero locus of the dehomogenized equations. -/
noncomputable def complexProjectiveZeroLocusAffineOpenHomeomorph
    (hp : ∀ k, (p k).IsHomogeneous (d k)) (i : Fin (n + 1)) :
    ↥(complexProjectiveZeroLocus p ∩ Projectivization.affineOpen i) ≃ₜ
      affineZeroLocus fun k ↦ dehomogenize i (p k) :=
  Projectivization.interAffineOpenHomeomorph
    (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)

/-- The homeomorphism `TauCeti.complexProjectiveZeroLocusAffineOpenHomeomorph` is the affine
chart. -/
@[simp]
theorem coe_complexProjectiveZeroLocusAffineOpenHomeomorph_apply
    (hp : ∀ k, (p k).IsHomogeneous (d k)) (i : Fin (n + 1))
    (L : ↥(complexProjectiveZeroLocus p ∩ Projectivization.affineOpen i)) :
    (complexProjectiveZeroLocusAffineOpenHomeomorph hp i L : Fin n → ℂ) =
      Projectivization.affineChart i L := by
  simp [complexProjectiveZeroLocusAffineOpenHomeomorph]

/-- The inverse of `TauCeti.complexProjectiveZeroLocusAffineOpenHomeomorph` is the inverse affine
chart, sending `z` to `[z₀ : ⋯ : 1 : ⋯ : zₙ₋₁]`. -/
@[simp]
theorem coe_complexProjectiveZeroLocusAffineOpenHomeomorph_symm_apply
    (hp : ∀ k, (p k).IsHomogeneous (d k)) (i : Fin (n + 1))
    (z : affineZeroLocus fun k ↦ dehomogenize i (p k)) :
    ((complexProjectiveZeroLocusAffineOpenHomeomorph hp i).symm z : ℙ ℂ (Fin (n + 1) → ℂ)) =
      (Projectivization.affineChart i).symm z := by
  simp [complexProjectiveZeroLocusAffineOpenHomeomorph]

/-- **A hyperplane is a coordinate hyperplane after a linear change of coordinates.** For a
nonzero linear form `ℓ`, some linear automorphism `φ` of `ℂⁿ⁺¹` maps the hyperplane `{ℓ = 0}` onto
a coordinate hyperplane `{x_i = 0}`, the complement of the standard affine open `U_i`: replace the
coordinate `i`, where `ℓ i ≠ 0`, by `ℓ`. -/
theorem exists_mapProjectivization_notMem_affineOpen_iff {ℓ : Fin (n + 1) → ℂ} (hℓ : ℓ ≠ 0) :
    ∃ (i : Fin (n + 1)) (φ : (Fin (n + 1) → ℂ) ≃L[ℂ] Fin (n + 1) → ℂ),
      ∀ L : ℙ ℂ (Fin (n + 1) → ℂ), φ.mapProjectivization L ∉ Projectivization.affineOpen i ↔
        L ∈ complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hℓ
  obtain ⟨φ, hφ⟩ := ContinuousLinearMap.exists_pi_update_equiv
    (LinearMap.toContinuousLinearMap (dotProductBilin ℂ ℂ ℓ)) i
    (by simpa using hi.isUnit) (continuous_id.mul continuous_const)
  have hφi (v : Fin (n + 1) → ℂ) : φ v i = ℓ ⬝ᵥ v := by
    rw [← ContinuousLinearEquiv.coe_coe, hφ]
    simp
  refine ⟨i, φ, fun L ↦ ?_⟩
  rw [mem_complexProjectiveZeroLocus_replicateRow_toMvPolynomial_iff, ← hφi]
  conv_lhs => rw [← L.mk_rep, φ.mapProjectivization_mk, Projectivization.mk_mem_affineOpen_iff,
    not_not]

end AffineChart

end TauCeti
