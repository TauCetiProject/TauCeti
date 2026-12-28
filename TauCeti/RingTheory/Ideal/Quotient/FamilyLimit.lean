/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

/-!
# Inverse limits of quotient rings along a family of ideals

For a family `I : ι → Ideal A` of ideals of a commutative `R`-algebra `A`, the *ideal-family limit*
`TauCeti.IdealFamilyLimit R I = lim_i A/I i` is the `R`-algebra of families `x i ∈ A/I i` that are
compatible with every reduction map: whenever `I j ≤ I i`, reducing `x j` modulo `I i` gives `x i`.
It carries the topology induced from the product of the discrete quotients, for which it is a
complete Hausdorff topological ring.

If the family is directed, that is, any two of the ideals contain a third one, then the kernels of
the projections form a neighborhood basis of `0` and the image of `A` is dense. So the limit is the
completion of `A` for the topology in which the ideals `I i` form a neighborhood basis of `0`. No
countability, finite generation or separatedness is assumed.

For `A = R[X]` and the principal ideals of a family of polynomials, this is the limit
`TauCeti.PolyFamilyLimit`, which is built on the quotients `AdjoinRoot`.

## Main definitions

* `TauCeti.idealFamilyCompat R I`: the subalgebra of compatible families in `∏ i, A/I i`.
* `TauCeti.IdealFamilyLimit R I`: the limit, with its inverse-limit topology.
* `TauCeti.IdealFamilyLimit.proj i`: the projection to `A/I i`.
* `TauCeti.IdealFamilyLimit.liftCompatAlgHom`: the algebra map induced by a compatible family of
  algebra maps into the quotients.
* `TauCeti.IdealFamilyLimit.of R I`: the map from `A` to the limit.

## Main results

* `TauCeti.IdealFamilyLimit.ext`: an element is determined by its projections.
* `TauCeti.IdealFamilyLimit.liftCompatAlgHom_unique`: the universal property of the inverse limit.
* `TauCeti.IdealFamilyLimit.continuous_iff`: a map into the limit is continuous exactly when all
  its coordinates are locally constant.
* `TauCeti.IdealFamilyLimit.hasBasis_nhds_zero`, `TauCeti.IdealFamilyLimit.denseRange_of`: for a
  directed family, the kernels of the projections form a neighborhood basis of `0`, and the image
  of `A` is dense.
-/

public section

open Filter Topology

namespace TauCeti

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

variable (R) in
/-- The compatible families in `∏ i, A/I i`: those `x` for which, whenever `I j ≤ I i`, the
reduction from the quotient by `I j` to the quotient by `I i` sends `x j` to `x i`. -/
def idealFamilyCompat (I : ι → Ideal A) : Subalgebra R (∀ i, A ⧸ I i) where
  carrier := {x | ∀ (i j : ι) (h : I j ≤ I i), Ideal.Quotient.factor h (x j) = x i}
  mul_mem' hx hy i j h := by simp only [Pi.mul_apply, map_mul, hx i j h, hy i j h]
  add_mem' hx hy i j h := by simp only [Pi.add_apply, map_add, hx i j h, hy i j h]
  algebraMap_mem' r _ _ h := (Ideal.Quotient.factorₐ R h).commutes r

theorem mem_idealFamilyCompat {I : ι → Ideal A} {x : ∀ i, A ⧸ I i} :
    x ∈ idealFamilyCompat R I ↔
      ∀ (i j : ι) (h : I j ≤ I i), Ideal.Quotient.factor h (x j) = x i :=
  Iff.rfl

variable (R) in
/-- The ideal-family limit `lim_i A/I i`: the algebra of families of residues compatible with the
reductions along the inclusions between members of the family `I`. -/
abbrev IdealFamilyLimit (I : ι → Ideal A) := ↥(idealFamilyCompat R I)

namespace IdealFamilyLimit

variable {I : ι → Ideal A}

/-- The projection `lim_i A/I i → A/I i` to the coordinate indexed by `i`. -/
def proj (i : ι) : IdealFamilyLimit R I →ₐ[R] A ⧸ I i :=
  (Pi.evalAlgHom R (fun i ↦ A ⧸ I i) i).comp (idealFamilyCompat R I).val

theorem proj_apply (i : ι) (x : IdealFamilyLimit R I) : proj i x = (x : ∀ i, A ⧸ I i) i :=
  (rfl)

@[simp]
theorem proj_mk (i : ι) (x : ∀ i, A ⧸ I i) (hx : x ∈ idealFamilyCompat R I) :
    proj i (⟨x, hx⟩ : IdealFamilyLimit R I) = x i :=
  (rfl)

/-- The transition equation: for `I j ≤ I i`, reducing the coordinate at `j` modulo `I i` gives the
coordinate at `i`. -/
@[simp]
theorem factor_proj {i j : ι} (hij : I j ≤ I i) (x : IdealFamilyLimit R I) :
    Ideal.Quotient.factor hij (proj j x) = proj i x :=
  mem_idealFamilyCompat.mp x.property i j hij

/-- An element of the limit is determined by its projections. -/
@[ext]
theorem ext {x y : IdealFamilyLimit R I} (hxy : ∀ i, proj i x = proj i y) : x = y :=
  Subtype.ext (funext hxy)

section liftCompatAlgHom

variable {B : Type*} [Semiring B] [Algebra R B] {φ : ∀ i, B →ₐ[R] A ⧸ I i}

/-- The universal property of the inverse limit: a family of algebra maps `B → A/I i` compatible
with the reductions induces an algebra map into the limit. -/
def liftCompatAlgHom (φ : ∀ i, B →ₐ[R] A ⧸ I i)
    (hφ : ∀ (i j : ι) (hij : I j ≤ I i) (b : B), Ideal.Quotient.factor hij (φ j b) = φ i b) :
    B →ₐ[R] IdealFamilyLimit R I :=
  (AlgHom.pi φ).codRestrict _ fun b ↦ mem_idealFamilyCompat.mpr fun i j hij ↦ hφ i j hij b

/-- The coordinate at `i` of the induced map is `φ i`. -/
@[simp]
theorem proj_liftCompatAlgHom (hφ) (i : ι) (b : B) : proj i (liftCompatAlgHom φ hφ b) = φ i b :=
  (rfl)

/-- The induced map is the only algebra map with the given projections. -/
theorem liftCompatAlgHom_unique (hφ) (ψ : B →ₐ[R] IdealFamilyLimit R I)
    (hψ : ∀ i, (proj i).comp ψ = φ i) : ψ = liftCompatAlgHom φ hφ :=
  AlgHom.ext fun b ↦ ext fun i ↦ by rw [proj_liftCompatAlgHom, ← hψ, AlgHom.comp_apply]

end liftCompatAlgHom

variable (R I) in
/-- The map `A → lim_i A/I i` sending an element to its family of residues. -/
def of : A →ₐ[R] IdealFamilyLimit R I :=
  liftCompatAlgHom (fun i ↦ Ideal.Quotient.mkₐ R (I i)) fun _ _ h a ↦ Ideal.Quotient.factor_mk h a

@[simp]
theorem proj_of (i : ι) (a : A) : proj i (of R I a) = Ideal.Quotient.mk (I i) a :=
  (rfl)

/-- Every projection is surjective. -/
theorem proj_surjective (i : ι) : Function.Surjective (proj (R := R) (I := I) i) := fun y ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨of R I a, proj_of i a⟩

/-! ### The inverse-limit topology -/

/-- The inverse-limit topology on `IdealFamilyLimit R I`, induced from the product of the discrete
quotients `A/I i`. -/
instance instTopologicalSpace (I : ι → Ideal A) : TopologicalSpace (IdealFamilyLimit R I) :=
  .induced Subtype.val (@Pi.topologicalSpace ι (fun i ↦ A ⧸ I i) fun _ ↦ ⊥)

/-- A map into `IdealFamilyLimit R I` is continuous if and only if all its coordinates are locally
constant. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → IdealFamilyLimit R I} :
    Continuous f ↔ ∀ i, IsLocallyConstant (proj i ∘ f) := by
  let _ : ∀ i, TopologicalSpace (A ⧸ I i) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (A ⧸ I i) := fun _ ↦ discreteTopology_bot _
  simp only [IsLocallyConstant.iff_continuous]
  exact continuous_induced_rng.trans continuous_pi_iff

/-- Every projection is locally constant. -/
theorem isLocallyConstant_proj (i : ι) :
    IsLocallyConstant (proj i : IdealFamilyLimit R I → A ⧸ I i) :=
  continuous_iff.1 continuous_id i

/-- The neighborhoods of `x` are generated by the sets of elements with the same coordinate as `x`
at one index. -/
theorem nhds_eq_iInf (x : IdealFamilyLimit R I) : 𝓝 x = ⨅ i, 𝓟 {y | proj i y = proj i x} := by
  let _ : ∀ i, TopologicalSpace (A ⧸ I i) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (A ⧸ I i) := fun _ ↦ discreteTopology_bot _
  simp only [nhds_induced, nhds_pi, Filter.pi, nhds_discrete, comap_iInf, comap_pure,
    comap_principal, proj_apply]
  -- `{y | y i = x i}` is the preimage of `{x i}` under evaluation at `i`.
  rfl

/-- `IdealFamilyLimit R I` is a topological ring: it is a subring of the product of the discrete
rings `A/I i`, with the induced topology. -/
instance (I : ι → Ideal A) : IsTopologicalRing (IdealFamilyLimit R I) := by
  let _ : ∀ i, TopologicalSpace (A ⧸ I i) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (A ⧸ I i) := fun _ ↦ discreteTopology_bot _
  exact Subring.instIsTopologicalRing (idealFamilyCompat R I).toSubring

/-- `IdealFamilyLimit R I` is Hausdorff. -/
instance (I : ι → Ideal A) : T2Space (IdealFamilyLimit R I) := by
  let _ : ∀ i, TopologicalSpace (A ⧸ I i) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (A ⧸ I i) := fun _ ↦ discreteTopology_bot _
  exact inferInstance

/-- The canonical additive-group uniform structure on `IdealFamilyLimit R I` compatible with its
inverse-limit topology. -/
instance (I : ι → Ideal A) : UniformSpace (IdealFamilyLimit R I) :=
  IsTopologicalAddGroup.rightUniformSpace (IdealFamilyLimit R I)

instance (I : ι → Ideal A) : IsUniformAddGroup (IdealFamilyLimit R I) :=
  isUniformAddGroup_of_addCommGroup

/-- `IdealFamilyLimit R I` is complete for its group uniformity: the compatible families are closed
in the product of the discrete, hence complete, quotients `A/I i`. -/
instance (I : ι → Ideal A) : CompleteSpace (IdealFamilyLimit R I) := by
  let _ : ∀ i, UniformSpace (A ⧸ I i) := fun _ ↦ ⊥
  have hind : IsInducing (idealFamilyCompat R I).val := IsInducing.subtypeVal
  have hclosed : IsClosed (idealFamilyCompat R I : Set (∀ i, A ⧸ I i)) := by
    simp only [← SetLike.setOfPred_mem_eq, mem_idealFamilyCompat, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)
  have hrange : Set.range (idealFamilyCompat R I).val = idealFamilyCompat R I := Subtype.range_val
  exact (AddMonoidHom.isUniformInducing_of_isInducing hind).completeSpace
    (hrange ▸ hclosed.isComplete)

/-- For a directed family, the elements with the same coordinate as `x` at one index form a
neighborhood basis of `x`. -/
theorem hasBasis_nhds [Nonempty ι] (hI : Directed (· ≥ ·) I) (x : IdealFamilyLimit R I) :
    (𝓝 x).HasBasis (fun _ : ι ↦ True) fun i ↦ {y | proj i y = proj i x} := by
  rw [nhds_eq_iInf]
  refine hasBasis_iInf_principal fun i j ↦ ?_
  obtain ⟨k, hik, hjk⟩ := hI i j
  refine ⟨k, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, ← factor_proj hik, hy, factor_proj hik]
  · rw [Set.mem_ofPred_eq, ← factor_proj hjk, hy, factor_proj hjk]

/-- For a directed family, the kernels of the projections form a neighborhood basis of `0`. -/
theorem hasBasis_nhds_zero [Nonempty ι] (hI : Directed (· ≥ ·) I) :
    (𝓝 (0 : IdealFamilyLimit R I)).HasBasis (fun _ : ι ↦ True)
      fun i ↦ (RingHom.ker (proj (R := R) (I := I) i : IdealFamilyLimit R I →+* A ⧸ I i) :
        Set (IdealFamilyLimit R I)) := by
  convert hasBasis_nhds hI (0 : IdealFamilyLimit R I) using 2 with i
  ext y
  simp

/-- For a directed family, the image of `A` is dense in `lim_i A/I i`. -/
theorem denseRange_of (hI : Directed (· ≥ ·) I) : DenseRange (of R I) := by
  intro x
  cases isEmpty_or_nonempty ι
  · exact subset_closure ⟨0, ext isEmptyElim⟩
  refine (mem_closure_iff_nhds_basis (hasBasis_nhds hI x)).2 fun i _ ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj i x)
  exact ⟨of R I a, ⟨a, rfl⟩, by rw [Set.mem_ofPred_eq, proj_of, ha]⟩

end IdealFamilyLimit

end TauCeti
