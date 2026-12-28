/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Algebra.Algebra.Equiv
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

For `A = R[X]` and the principal ideals of a family of polynomials, this is the polynomial-family
limit `TauCeti.PolyFamilyLimit`.

## Main definitions

* `TauCeti.idealFamilyCompat R I`: the subalgebra of compatible families in `∏ i, A/I i`.
* `TauCeti.IdealFamilyLimit R I`: the limit, with its inverse-limit topology.
* `TauCeti.IdealFamilyLimit.proj i`: the projection to `A/I i`.
* `TauCeti.IdealFamilyLimit.liftCompatAlgHom`: the algebra map induced by a compatible family of
  algebra maps into the quotients.
* `TauCeti.IdealFamilyLimit.of R I`: the map from `A` to the limit.
* `TauCeti.IdealFamilyLimit.congr`: the isomorphism of the limits along two families of ideals, of
  possibly different algebras, induced by compatible isomorphisms of the quotients.

## Main results

* `TauCeti.IdealFamilyLimit.ext`: an element is determined by its projections.
* `TauCeti.IdealFamilyLimit.liftCompatAlgHom_unique`: the universal property of the inverse limit.
* `TauCeti.IdealFamilyLimit.continuous_iff`: a map into the limit is continuous exactly when all
  its coordinates are locally constant.
-/

public section

open Topology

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
reductions along the inclusions between members of the family `I`.

This is not an abbreviation for the subtype of `∏ i, A/I i`: if `A` has a topology, that subtype has
the topology induced from the quotient topologies, which is not the inverse-limit topology of the
discrete quotients. The body is exposed for the ring and algebra instances, which are those of the
subalgebra. -/
@[expose] def IdealFamilyLimit (I : ι → Ideal A) := ↥(idealFamilyCompat R I)

namespace IdealFamilyLimit

variable {I : ι → Ideal A}

instance (I : ι → Ideal A) : CommRing (IdealFamilyLimit R I) :=
  inferInstanceAs (CommRing (idealFamilyCompat R I))

instance {S : Type*} [CommSemiring S] [Algebra S R] [Algebra S A] [IsScalarTower S R A]
    (I : ι → Ideal A) : Algebra S (IdealFamilyLimit R I) :=
  inferInstanceAs (Algebra S (idealFamilyCompat R I))

instance {S : Type*} [CommSemiring S] [Algebra S R] [Algebra S A] [IsScalarTower S R A]
    (I : ι → Ideal A) : IsScalarTower S R (IdealFamilyLimit R I) :=
  inferInstanceAs (IsScalarTower S R (idealFamilyCompat R I))

/-- The element of the limit with the coordinates `x i`, for a compatible family `x`. -/
def mk (x : ∀ i, A ⧸ I i) (hx : x ∈ idealFamilyCompat R I) : IdealFamilyLimit R I :=
  ⟨x, hx⟩

/-- The inclusion of the limit into the product of the quotients. -/
private def toPi : IdealFamilyLimit R I →ₐ[R] ∀ i, A ⧸ I i :=
  (idealFamilyCompat R I).val

/-- The projection `lim_i A/I i → A/I i` to the coordinate indexed by `i`. -/
def proj (i : ι) : IdealFamilyLimit R I →ₐ[R] A ⧸ I i :=
  (Pi.evalAlgHom R (fun i ↦ A ⧸ I i) i).comp toPi

@[simp]
theorem proj_mk (i : ι) (x : ∀ i, A ⧸ I i) (hx : x ∈ idealFamilyCompat R I) :
    proj i (mk x hx) = x i :=
  (rfl)

/-- The transition equation: for `I j ≤ I i`, reducing the coordinate at `j` modulo `I i` gives the
coordinate at `i`. -/
@[simp]
theorem factor_proj {i j : ι} (hij : I j ≤ I i) (x : IdealFamilyLimit R I) :
    Ideal.Quotient.factor hij (proj j x) = proj i x :=
  mem_idealFamilyCompat.mp x.property i j hij

/-- `factor_proj` as an equality of algebra maps out of the limit. -/
@[simp]
theorem factor_comp_proj {i j : ι} (hij : I j ≤ I i) :
    (Ideal.Quotient.factorₐ R hij).comp (proj j) = proj (R := R) (I := I) i :=
  AlgHom.ext (factor_proj hij)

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

theorem proj_comp_liftCompatAlgHom (hφ) (i : ι) :
    (proj i).comp (liftCompatAlgHom φ hφ) = φ i :=
  AlgHom.ext (proj_liftCompatAlgHom hφ i)

/-- Two algebra maps into the limit agree when all their projections agree. -/
theorem algHom_ext {ψ₁ ψ₂ : B →ₐ[R] IdealFamilyLimit R I}
    (hψ : ∀ i, (proj i).comp ψ₁ = (proj i).comp ψ₂) : ψ₁ = ψ₂ :=
  AlgHom.ext fun b ↦ ext fun i ↦ DFunLike.congr_fun (hψ i) b

/-- The induced map is the only algebra map with the given projections. -/
theorem liftCompatAlgHom_unique (hφ) (ψ : B →ₐ[R] IdealFamilyLimit R I)
    (hψ : ∀ i, (proj i).comp ψ = φ i) : ψ = liftCompatAlgHom φ hφ :=
  algHom_ext fun i ↦ by rw [hψ, proj_comp_liftCompatAlgHom]

end liftCompatAlgHom

variable (R I) in
/-- The map `A → lim_i A/I i` sending an element to its family of residues. -/
def of : A →ₐ[R] IdealFamilyLimit R I :=
  liftCompatAlgHom (fun i ↦ Ideal.Quotient.mkₐ R (I i)) fun _ _ h a ↦ Ideal.Quotient.factor_mk h a

@[simp]
theorem proj_of (i : ι) (a : A) : proj i (of R I a) = Ideal.Quotient.mk (I i) a :=
  (rfl)

theorem proj_comp_of (i : ι) : (proj i).comp (of R I) = Ideal.Quotient.mkₐ R (I i) :=
  AlgHom.ext (proj_of i)

/-- Every projection is surjective. -/
theorem proj_surjective (i : ι) : Function.Surjective (proj (R := R) (I := I) i) := fun y ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨of R I a, proj_of i a⟩

/-! ### The inverse-limit topology -/

/-- The inverse-limit topology on `IdealFamilyLimit R I`: the initial topology of the projections
into the discrete quotients `A/I i`. -/
instance instTopologicalSpace (I : ι → Ideal A) : TopologicalSpace (IdealFamilyLimit R I) :=
  ⨅ i, .induced (proj i) ⊥

variable (R) in
/-- The topology on `IdealFamilyLimit R I` is the initial topology of the projections into the
discrete quotients. -/
theorem topologicalSpace_eq_iInf_induced (I : ι → Ideal A) :
    instTopologicalSpace (R := R) I = ⨅ i, .induced (proj i) ⊥ :=
  (rfl)

/-- A map into `IdealFamilyLimit R I` is continuous if and only if all its coordinates are locally
constant. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → IdealFamilyLimit R I} :
    Continuous f ↔ ∀ i, IsLocallyConstant (proj i ∘ f) := by
  let _ : ∀ i, TopologicalSpace (A ⧸ I i) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (A ⧸ I i) := fun _ ↦ discreteTopology_bot _
  simp only [IsLocallyConstant.iff_continuous, continuous_iInf_rng, continuous_induced_rng]

/-- Every projection is locally constant. -/
theorem isLocallyConstant_proj (i : ι) :
    IsLocallyConstant (proj i : IdealFamilyLimit R I → A ⧸ I i) :=
  continuous_iff.1 continuous_id i

/-- Every projection is continuous, for any topology on the quotient. -/
@[fun_prop, continuity]
theorem continuous_proj (i : ι) [TopologicalSpace (A ⧸ I i)] :
    Continuous (proj (R := R) (I := I) i) :=
  (isLocallyConstant_proj i).continuous

/-- The topology of the limit is induced from the product of the discrete quotients. -/
private theorem isInducing_toPi [∀ i, TopologicalSpace (A ⧸ I i)]
    [∀ i, DiscreteTopology (A ⧸ I i)] : IsInducing (toPi (R := R) (I := I)) := by
  refine ⟨?_⟩
  simp only [topologicalSpace_eq_iInf_induced, Pi.topologicalSpace, induced_iInf, induced_compose,
    DiscreteTopology.eq_bot]
  -- `proj i` is by definition the coordinate at `i` of `toPi`.
  rfl

/-- `IdealFamilyLimit R I` is a topological ring: the coordinates of sums, products and negatives
are locally constant. -/
instance (I : ι → Ideal A) : IsTopologicalRing (IdealFamilyLimit R I) :=
  have hfst (i : ι) := (isLocallyConstant_proj (R := R) (I := I) i).comp_continuous
    (continuous_fst (Y := IdealFamilyLimit R I))
  have hsnd (i : ι) := (isLocallyConstant_proj (R := R) (I := I) i).comp_continuous
    (continuous_snd (X := IdealFamilyLimit R I))
  { continuous_add := continuous_iff.2 fun i ↦ by
      simpa [Function.comp_def, Pi.add_def] using (hfst i).add (hsnd i)
    continuous_mul := continuous_iff.2 fun i ↦ by
      simpa [Function.comp_def, Pi.mul_def] using (hfst i).mul (hsnd i)
    continuous_neg := continuous_iff.2 fun i ↦ by
      simpa [Function.comp_def, Pi.neg_def] using (isLocallyConstant_proj i).neg }

/-- `IdealFamilyLimit R I` is Hausdorff. -/
instance (I : ι → Ideal A) : T2Space (IdealFamilyLimit R I) := by
  let _ : ∀ i, TopologicalSpace (A ⧸ I i) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (A ⧸ I i) := fun _ ↦ discreteTopology_bot _
  exact .of_injective_continuous (fun _ _ h ↦ ext (congrFun h))
    (isInducing_toPi (R := R)).continuous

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
  have hclosed : IsClosed (idealFamilyCompat R I : Set (∀ i, A ⧸ I i)) := by
    simp only [← SetLike.setOfPred_mem_eq, mem_idealFamilyCompat, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)
  have hrange : Set.range (toPi (R := R) (I := I)) = idealFamilyCompat R I := Subtype.range_val
  exact (AddMonoidHom.isUniformInducing_of_isInducing (isInducing_toPi (R := R))).completeSpace
    (hrange ▸ hclosed.isComplete)

/-! ### Comparison of limits -/

section congr

variable {B : Type*} [CommRing B] [Algebra R B] {J : ι → Ideal B}

/-- The map of limits induced by compatible isomorphisms of the quotients. -/
private def mapOfCompat (φ : ∀ i, (A ⧸ I i) ≃ₐ[R] B ⧸ J i) (h : ∀ i j, J j ≤ J i → I j ≤ I i)
    (hφ : ∀ (i j : ι) (hij : J j ≤ J i) (x : A ⧸ I j),
      Ideal.Quotient.factor hij (φ j x) = φ i (Ideal.Quotient.factor (h i j hij) x)) :
    IdealFamilyLimit R I →ₐ[R] IdealFamilyLimit R J :=
  liftCompatAlgHom (fun i ↦ (φ i).toAlgHom.comp (proj i)) fun i j hij x ↦ by simp [hφ i j hij]

private theorem proj_mapOfCompat {φ : ∀ i, (A ⧸ I i) ≃ₐ[R] B ⧸ J i} {h hφ} (i : ι)
    (x : IdealFamilyLimit R I) : proj i (mapOfCompat φ h hφ x) = φ i (proj i x) :=
  proj_liftCompatAlgHom _ i x

private theorem continuous_mapOfCompat {φ : ∀ i, (A ⧸ I i) ≃ₐ[R] B ⧸ J i} {h hφ} :
    Continuous (mapOfCompat φ h hφ) := continuous_iff.2 fun i ↦ by
  simpa only [Function.comp_def, proj_mapOfCompat] using (isLocallyConstant_proj i).comp (φ i)

variable (e : ∀ i, (A ⧸ I i) ≃ₐ[R] B ⧸ J i) (hIJ : ∀ i j, I j ≤ I i ↔ J j ≤ J i)
  (he : ∀ (i j : ι) (hij : I j ≤ I i) (x : A ⧸ I j),
    Ideal.Quotient.factor ((hIJ i j).1 hij) (e j x) = e i (Ideal.Quotient.factor hij x))

include he in
private theorem factor_symm_apply (i j : ι) (hij : I j ≤ I i) (y : B ⧸ J j) :
    Ideal.Quotient.factor hij ((e j).symm y) =
      (e i).symm (Ideal.Quotient.factor ((hIJ i j).1 hij) y) :=
  (e i).injective <| by simp [← he i j hij]

/-- If the ideals `I i` of `A` are ordered as the ideals `J i` of `B`, then isomorphisms
`A/I i ≃ B/J i` compatible with the reductions induce an isomorphism of topological algebras of the
limits. -/
def congr : IdealFamilyLimit R I ≃A[R] IdealFamilyLimit R J where
  toAlgEquiv := AlgEquiv.ofAlgHom
    (mapOfCompat e (fun i j ↦ (hIJ i j).2) fun i j hij ↦ he i j ((hIJ i j).2 hij))
    (mapOfCompat (fun i ↦ (e i).symm) (fun i j ↦ (hIJ i j).1)
      (factor_symm_apply e hIJ he))
    (AlgHom.ext fun y ↦ ext fun i ↦ by simp [proj_mapOfCompat])
    (AlgHom.ext fun x ↦ ext fun i ↦ by simp [proj_mapOfCompat])
  continuous_toFun := continuous_mapOfCompat
  continuous_invFun := continuous_mapOfCompat

/-- The coordinate at `i` of the comparison of limits is the given isomorphism. -/
@[simp]
theorem proj_congr (i : ι) (x : IdealFamilyLimit R I) :
    proj i (congr e hIJ he x) = e i (proj i x) :=
  proj_mapOfCompat (hφ := fun i j hij ↦ he i j ((hIJ i j).2 hij)) i x

/-- The coordinate at `i` of the inverse comparison of limits is the inverse of the given
isomorphism. -/
@[simp]
theorem proj_congr_symm (i : ι) (y : IdealFamilyLimit R J) :
    proj i ((congr e hIJ he).symm y) = (e i).symm (proj i y) :=
  proj_mapOfCompat (hφ := factor_symm_apply e hIJ he) i y

end congr

end IdealFamilyLimit

end TauCeti
