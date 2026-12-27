/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TensorProduct.UniversalProperty
public import TauCeti.RingTheory.Huber.Pair
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Algebra.Algebra.Subalgebra.Directed
import TauCeti.RingTheory.Huber.Completion.Basic
import TauCeti.RingTheory.Huber.AdicHom.Completion
import TauCeti.Topology.Algebra.UniformRing
import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Surjective

/-!
# The separated completed tensor ring

`TauCeti.Huber.CompletedTensor A B C` is the separated completion of `B ⊗[A] C` for
the tensor topology along adic structure maps. It is a complete Hausdorff Huber ring.
Its two coprojections represent compatible continuous ring maps into complete Hausdorff
nonarchimedean commutative rings, with no adicness condition on these outgoing maps.

This module constructs the ring and its continuous universal property. Rings of integral
elements are additional data and are not part of this ring-level construction; the closure of
the image of a ring of integral elements of `B ⊗[A] C` is again one
(`TauCeti.Huber.CompletedTensor.isRingOfIntegralElements_topologicalClosure_map_toCompletion`),
which is what the completed tensor product of Huber pairs uses.

When `B` is complete and Hausdorff, the universal property gives the multiplication map
`TauCeti.Huber.CompletedTensor.mulRingHom : B ⊗̂_A B → B`, the continuous extension of
`b ⊗ b' ↦ b * b'`.

## References

* S. Morel, *Adic spaces*, §II.3.2, Proposition II.3.2.1.
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §3, proof of Lemma 3.9(i).
-/

public section

open TensorProduct Algebra.TensorProduct UniformSpace Topology

namespace TauCeti.Huber

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]

/-- The tensor topology, registered locally on the algebraic tensor product. -/
noncomputable local instance tensorTopologyInstance : TopologicalSpace (B ⊗[A] C) :=
  tensorTopology A B C

local instance tensorTopologicalRing : IsTopologicalRing (B ⊗[A] C) :=
  isTopologicalRing_tensorTopology A B C

local instance tensorHuberRing : IsHuberRing (B ⊗[A] C) :=
  isHuberRing_tensorTopology A B C

/-- The additive group uniformity of the tensor topology. -/
noncomputable local instance tensorUniformity : UniformSpace (B ⊗[A] C) :=
  IsTopologicalAddGroup.rightUniformSpace _

local instance tensorUniformAddGroup : IsUniformAddGroup (B ⊗[A] C) :=
  isUniformAddGroup_of_addCommGroup

/-- The separated completed tensor ring along adic structure maps, without a chosen plus ring. -/
def CompletedTensor := Completion (B ⊗[A] C)

namespace CompletedTensor

noncomputable instance : CommRing (CompletedTensor A B C) :=
  inferInstanceAs (CommRing (Completion (B ⊗[A] C)))

noncomputable instance : UniformSpace (CompletedTensor A B C) :=
  inferInstanceAs (UniformSpace (Completion (B ⊗[A] C)))

instance : IsUniformAddGroup (CompletedTensor A B C) :=
  inferInstanceAs (IsUniformAddGroup (Completion (B ⊗[A] C)))

instance : IsTopologicalRing (CompletedTensor A B C) :=
  inferInstanceAs (IsTopologicalRing (Completion (B ⊗[A] C)))

instance : CompleteSpace (CompletedTensor A B C) :=
  inferInstanceAs (CompleteSpace (Completion (B ⊗[A] C)))

instance : T2Space (CompletedTensor A B C) :=
  inferInstanceAs (T2Space (Completion (B ⊗[A] C)))

/-- Completion of the tensor topology is a Huber ring. -/
instance : IsHuberRing (CompletedTensor A B C) :=
  inferInstanceAs (IsHuberRing (Completion (B ⊗[A] C)))

/-- The canonical map from the algebraic tensor product to its separated completion. -/
noncomputable def toCompletion : B ⊗[A] C →+* CompletedTensor A B C := Completion.coeRingHom

/-- The left coprojection of the completed tensor ring. -/
noncomputable def inl : B →+* CompletedTensor A B C :=
  (toCompletion A B C).comp includeLeftRingHom

/-- The right coprojection of the completed tensor ring. -/
noncomputable def inr : C →+* CompletedTensor A B C :=
  (toCompletion A B C).comp (includeRight : C →ₐ[A] B ⊗[A] C).toRingHom

/-- The canonical map sends pure tensors to products of the two coprojections. -/
@[simp] theorem toCompletion_tmul (b : B) (c : C) :
    toCompletion A B C (b ⊗ₜ[A] c) = inl A B C b * inr A B C c := by
  simpa only [inl, inr, RingHom.comp_apply, includeLeftRingHom_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, includeRight_apply,
    tmul_mul_tmul, mul_one, one_mul] using
    (map_mul (toCompletion A B C) (b ⊗ₜ[A] (1 : C)) ((1 : B) ⊗ₜ[A] c))

/-- The two coprojections agree on the base ring. -/
@[simp] theorem inl_comp_algebraMap : (inl A B C).comp (algebraMap A B) =
    (inr A B C).comp (algebraMap A C) := by
  ext a
  simp [inl, inr, ← Algebra.TensorProduct.algebraMap_apply]

/-- The base algebra structure is induced by the left coprojection. -/
noncomputable instance : Algebra A (CompletedTensor A B C) :=
  ((inl A B C).comp (algebraMap A B)).toAlgebra

/-- The base map is the composite through the left factor. -/
theorem algebraMap_eq_inl : algebraMap A (CompletedTensor A B C) =
    (inl A B C).comp (algebraMap A B) := (rfl)

/-- The left coprojection preserves the base algebra map. -/
@[simp] theorem inl_algebraMap (a : A) :
    inl A B C (algebraMap A B a) = algebraMap A (CompletedTensor A B C) a := (rfl)

/-- The right coprojection preserves the base algebra map. -/
@[simp] theorem inr_algebraMap (a : A) :
    inr A B C (algebraMap A C a) = algebraMap A (CompletedTensor A B C) a :=
  (RingHom.congr_fun (inl_comp_algebraMap A B C) a).symm

/-- The canonical tensor map is continuous. -/
@[fun_prop] theorem continuous_toCompletion : Continuous (toCompletion A B C) :=
  Completion.continuous_coe _

/-- The left coprojection is continuous. -/
@[fun_prop] theorem continuous_inl : Continuous (inl A B C) :=
  (continuous_toCompletion A B C).comp (isAdicHom_includeLeft_tensorTopology A B C).continuous

/-- The right coprojection is continuous. -/
@[fun_prop] theorem continuous_inr : Continuous (inr A B C) :=
  (continuous_toCompletion A B C).comp (isAdicHom_includeRight_tensorTopology A B C).continuous

/-- The tensor topology is induced from the completed tensor ring along the completion map. -/
theorem isInducing_toCompletion :
    letI := tensorTopology A B C
    Topology.IsInducing (toCompletion A B C) :=
  (Completion.isDenseInducing_coe (X := B ⊗[A] C)).isInducing

/-- An element of `B ⊗[A] C` is topologically nilpotent in `B ⊗̂[A] C` exactly when it is
topologically nilpotent for the tensor topology. -/
theorem isTopologicallyNilpotent_toCompletion_iff (z : B ⊗[A] C) :
    IsTopologicallyNilpotent (toCompletion A B C z) ↔
      letI := tensorTopology A B C
      IsTopologicallyNilpotent z := by
  let := tensorTopology A B C
  exact (isInducing_toCompletion A B C).isTopologicallyNilpotent_map_iff

/-- An element of `B` is topologically nilpotent in `B ⊗̂[A] C` exactly when `b ⊗ 1` is
topologically nilpotent for the tensor topology. -/
theorem isTopologicallyNilpotent_inl_iff (b : B) :
    IsTopologicallyNilpotent (inl A B C b) ↔
      letI := tensorTopology A B C
      IsTopologicallyNilpotent (b ⊗ₜ[A] (1 : C)) := by
  rw [← isTopologicallyNilpotent_toCompletion_iff, toCompletion_tmul, map_one, mul_one]

/-- An element of `C` is topologically nilpotent in `B ⊗̂[A] C` exactly when `1 ⊗ c` is
topologically nilpotent for the tensor topology. -/
theorem isTopologicallyNilpotent_inr_iff (c : C) :
    IsTopologicallyNilpotent (inr A B C c) ↔
      letI := tensorTopology A B C
      IsTopologicallyNilpotent ((1 : B) ⊗ₜ[A] c) := by
  rw [← isTopologicallyNilpotent_toCompletion_iff, toCompletion_tmul, map_one, one_mul]

/-- The canonical tensor map is adic. -/
theorem isAdicHom_toCompletion : IsAdicHom (toCompletion A B C) := IsAdicHom.coeRingHom

/-- The left coprojection is adic. -/
theorem isAdicHom_inl : IsAdicHom (inl A B C) :=
  (isAdicHom_toCompletion A B C).comp (isAdicHom_includeLeft_tensorTopology A B C)

/-- The right coprojection is adic. -/
theorem isAdicHom_inr : IsAdicHom (inr A B C) :=
  (isAdicHom_toCompletion A B C).comp (isAdicHom_includeRight_tensorTopology A B C)

section LeftAlgebra

/-- The algebra structure on the completed tensor induced by its left coprojection.
Use this as a local instance when extending scalars along the left factor. -/
@[expose, instance_reducible] noncomputable def leftAlgebra : Algebra B (CompletedTensor A B C) :=
  (inl A B C).toAlgebra

attribute [local instance] leftAlgebra

/-- The structure map for the left algebra is the left coprojection. -/
theorem algebraMap_leftAlgebra :
    algebraMap B (CompletedTensor A B C) = inl A B C := (rfl)

/-- The left algebra structure map is adic. -/
theorem isAdicHom_leftAlgebra : IsAdicHom (algebraMap B (CompletedTensor A B C)) := by
  rw [algebraMap_leftAlgebra]
  exact isAdicHom_inl A B C

end LeftAlgebra

section RightAlgebra

/-- The algebra structure on the completed tensor induced by its right coprojection.
Use this as a local instance when tensoring again over the right factor. -/
@[instance_reducible] noncomputable def rightAlgebra : Algebra C (CompletedTensor A B C) :=
  (inr A B C).toAlgebra

attribute [local instance] rightAlgebra

/-- The structure map for the right algebra is the right coprojection. -/
@[simp] theorem algebraMap_rightAlgebra :
    algebraMap C (CompletedTensor A B C) = inr A B C := (rfl)

/-- The right algebra structure makes the iterated completed tensor well-defined. -/
theorem isAdicHom_rightAlgebra : IsAdicHom (algebraMap C (CompletedTensor A B C)) := by
  rw [algebraMap_rightAlgebra]
  exact isAdicHom_inr A B C

end RightAlgebra

/-- The base map to the completed tensor is adic, so completed tensors can be iterated. -/
instance : IsAdicHom (algebraMap A (CompletedTensor A B C)) := by
  rw [algebraMap_eq_inl]
  exact (isAdicHom_inl A B C).comp inferInstance

/-- A Tate left factor makes the completed tensor ring Tate. -/
instance [IsTateRing B] : IsTateRing (CompletedTensor A B C) :=
  IsTateRing.of_continuous (φ := inl A B C) (continuous_inl A B C)

/-- A Tate right factor makes the completed tensor ring Tate. -/
instance [IsTateRing C] : IsTateRing (CompletedTensor A B C) :=
  IsTateRing.of_continuous (φ := inr A B C) (continuous_inr A B C)

/-- A Tate base makes the completed tensor ring Tate: the image of a pseudouniformiser of `A`
under the continuous structure map is one (Wedhorn, *Adic Spaces*, Proposition 6.25). -/
instance [IsTateRing A] : IsTateRing (CompletedTensor A B C) :=
  IsTateRing.of_continuous (φ := algebraMap A (CompletedTensor A B C))
    (IsAdicHom.continuous inferInstance)

/-- Exactly the closure of zero dies in the separated completion. -/
theorem ker_toCompletion : RingHom.ker (toCompletion A B C) = (⊥ : Ideal (B ⊗[A] C)).closure :=
  Completion.ker_coeRingHom

/-- Algebraic tensors are dense in the separated completed tensor ring. -/
theorem denseRange_toCompletion : DenseRange (toCompletion A B C) := Completion.denseRange_coe

section

attribute [local instance] rightAlgebra

/-- With respect to `CompletedTensor.rightAlgebra`, the `C`-subalgebra generated by the image
of `inl A B C` is dense in `B ⊗̂_A C`. -/
theorem dense_adjoin_range_inl :
    Dense (Algebra.adjoin C (Set.range (inl A B C)) : Set (CompletedTensor A B C)) := by
  refine (denseRange_toCompletion A B C).mono ?_
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul b c =>
    rw [toCompletion_tmul, mul_comm, ← algebraMap_rightAlgebra]
    exact Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem _ c) (Algebra.subset_adjoin ⟨b, rfl⟩)
  | add x y hx hy =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy

/-- For base change of an affinoid chart in a tilde-limit, let `S i` be the stage image
in the completed tensor product. If these subalgebras are directed, contain the fixed factor
and collectively contain the image of a dense set in the varying factor, their union is dense. -/
theorem dense_iUnion_of_dense_inl {ι : Type*} [Nonempty ι]
    (S : ι → Subalgebra C (CompletedTensor A B C)) (hS : Directed (· ≤ ·) S)
    {s : Set B} (hs : Dense s)
    (hl : ∀ b ∈ s, ∃ i, inl A B C b ∈ S i) :
    Dense (⋃ i, (S i : Set (CompletedTensor A B C))) := by
  rw [← Subalgebra.coe_iSup_of_directed hS]
  let R := (⨆ i, S i).topologicalClosure
  have h : Algebra.adjoin C (Set.range (inl A B C)) ≤ R := by
    apply Algebra.adjoin_le
    rintro _ ⟨b, rfl⟩
    refine closure_mono ?_ (mem_closure_image (continuous_inl A B C).continuousAt (hs b))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hl x hx
    exact (le_iSup S i) hi
  intro x
  exact closure_minimal h isClosed_closure (dense_adjoin_range_inl A B C x)

end

/-- The completed tensor ring is the uniform completion of `B ⊗[A] C` for the tensor topology. -/
noncomputable def equivCompletion : CompletedTensor A B C ≃+* Completion (B ⊗[A] C) :=
  RingEquiv.refl _

/-- The identification with the uniform completion sends the image of `x ∈ B ⊗[A] C` to the
canonical image of `x`. -/
@[simp] theorem equivCompletion_toCompletion (x : B ⊗[A] C) :
    equivCompletion A B C (toCompletion A B C x) = x := (rfl)

/-- The identification with the uniform completion is a homeomorphism. -/
theorem isHomeomorph_equivCompletion : IsHomeomorph (equivCompletion A B C) :=
  (Homeomorph.refl (Completion (B ⊗[A] C))).isHomeomorph

/-- When `B ⊗[A] C` is complete and `T₀` for the tensor topology, the canonical map to its
separated completion is a homeomorphism. -/
theorem isHomeomorph_toCompletion
    (hc : letI := tensorTopology A B C
      letI := isTopologicalRing_tensorTopology A B C
      letI := IsTopologicalAddGroup.rightUniformSpace (B ⊗[A] C)
      CompleteSpace (B ⊗[A] C))
    (ht : letI := tensorTopology A B C; T0Space (B ⊗[A] C)) :
    letI := tensorTopology A B C
    IsHomeomorph (toCompletion A B C) := by
  let e : CompletedTensor A B C ≃+* B ⊗[A] C :=
    Completion.completeRingEquivSelf (B ⊗[A] C)
  have he : ⇑e.symm = toCompletion A B C :=
    Completion.coe_completeRingEquivSelf_symm (B ⊗[A] C)
  rw [← he]
  exact e.symm.toEquiv.isHomeomorph_iff.mpr
    ⟨(Completion.uniformContinuous_completeRingEquivSelf_symm _).continuous,
      (Completion.uniformContinuous_completeRingEquivSelf _).continuous⟩

/-- The closure of the image of a ring of integral elements of `B ⊗[A] C` with the tensor
topology is a ring of integral elements of the completed tensor ring (Wedhorn, Lemma 7.47). -/
theorem isRingOfIntegralElements_topologicalClosure_map_toCompletion
    {R : Subring (B ⊗[A] C)}
    (hR : letI := tensorTopology A B C
      haveI := isTopologicalRing_tensorTopology A B C
      haveI := isHuberRing_tensorTopology A B C
      IsRingOfIntegralElements R) :
    IsRingOfIntegralElements (R.map (toCompletion A B C)).topologicalClosure :=
  hR.completion

variable {A B C}

/-- Continuous maps out of the completed tensor ring are determined by the two factors. -/
theorem hom_ext {S : Type*} [Semiring S] [TopologicalSpace S] [T2Space S]
    {f g : CompletedTensor A B C →+* S}
    (hf : Continuous f) (hg : Continuous g)
    (hB : f.comp (inl A B C) = g.comp (inl A B C))
    (hC : f.comp (inr A B C) = g.comp (inr A B C)) : f = g := by
  apply Completion.ringHom_ext_of_continuous hf hg
  exact Algebra.TensorProduct.ringHom_ext hB hC

section OpenQuotient

variable {A' B' C' : Type*} [CommRing A'] [CommRing B'] [CommRing C'] [Algebra A' B']
  [Algebra A' C'] [TopologicalSpace A'] [TopologicalSpace B'] [TopologicalSpace C']
  [IsTopologicalRing A'] [IsTopologicalRing B'] [IsTopologicalRing C']
  [IsAdicHom (algebraMap A' B')] [IsAdicHom (algebraMap A' C')]

/-- A continuous map of completed tensor rings restricting on algebraic tensors to `f` is the
completion of `f`. -/
private theorem toAddMonoidHom_eq_completion
    (F : CompletedTensor A B C →+* CompletedTensor A' B' C') (hF : Continuous F)
    (f : B ⊗[A] C →+* B' ⊗[A'] C') (hfc : Continuous f)
    (hFf : F.comp (toCompletion A B C) = (toCompletion A' B' C').comp f) :
    (F.toAddMonoidHom : Completion (B ⊗[A] C) →+ Completion (B' ⊗[A'] C')) =
      f.toAddMonoidHom.completion hfc :=
  AddMonoidHom.ext <| congrFun <|
    Completion.ext hF (AddMonoidHom.continuous_completion _ hfc) fun x ↦
      (RingHom.congr_fun hFf x).trans (AddMonoidHom.completion_coe f.toAddMonoidHom hfc x).symm

/-- **Completion preserves open quotient maps of tensor products.** A continuous ring map `F` of
completed tensor rings which, on algebraic tensors, is an open quotient map `f` for the two
tensor topologies, is itself an open quotient map. Huber rings have countable bases of open
subgroups at zero, so this is the completion of an open surjection of first-countable
nonarchimedean groups (`AddMonoidHom.surjective_completion`). -/
theorem isOpenQuotientMap_of_comp_toCompletion
    (F : CompletedTensor A B C →+* CompletedTensor A' B' C') (hF : Continuous F)
    (f : B ⊗[A] C →+* B' ⊗[A'] C')
    (hf : letI := tensorTopology A B C
      letI := tensorTopology A' B' C'
      IsOpenQuotientMap f)
    (hFf : F.comp (toCompletion A B C) = (toCompletion A' B' C').comp f) :
    IsOpenQuotientMap F := by
  have hfc : Continuous f := hf.continuous
  have hFeq : (F : Completion (B ⊗[A] C) → Completion (B' ⊗[A'] C')) =
      f.toAddMonoidHom.completion hfc :=
    congrArg DFunLike.coe (toAddMonoidHom_eq_completion F hF f hfc hFf)
  refine ⟨?_, hF, ?_⟩
  · rw [hFeq]
    exact f.toAddMonoidHom.surjective_completion hfc hf.surjective hf.isOpenMap
  · rw [hFeq]
    exact f.toAddMonoidHom.isOpenMap_completion hfc hf.isOpenMap

/-- **Kernels of completed open maps of tensor products.** If a continuous ring map `F` of
completed tensor rings is, on algebraic tensors, a continuous open map `f` for the two tensor
topologies, then the kernel of `F` is the closure of the image of the kernel of `f`
(`AddMonoidHom.ker_completion`). -/
theorem coe_ker_of_comp_toCompletion
    (F : CompletedTensor A B C →+* CompletedTensor A' B' C') (hF : Continuous F)
    (f : B ⊗[A] C →+* B' ⊗[A'] C')
    (hfc : letI := tensorTopology A B C
      letI := tensorTopology A' B' C'
      Continuous f)
    (hfo : letI := tensorTopology A B C
      letI := tensorTopology A' B' C'
      IsOpenMap f)
    (hFf : F.comp (toCompletion A B C) = (toCompletion A' B' C').comp f) :
    (RingHom.ker F : Set (CompletedTensor A B C)) =
      closure (toCompletion A B C '' RingHom.ker f) := by
  have h := congrArg ((↑) : AddSubgroup (Completion (B ⊗[A] C)) → Set (Completion (B ⊗[A] C)))
    (f.toAddMonoidHom.ker_completion hfc hfo)
  rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_map,
    ← toAddMonoidHom_eq_completion F hF f hfc hFf] at h
  simp only [AddMonoidHom.coe_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at h
  rwa [RingHom.ker_eq, RingHom.ker_eq]

end OpenQuotient

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [NonarchimedeanRing R] [CompleteSpace R] [T0Space R]

/-- Compatible continuous maps from the factors extend to the completed tensor ring. -/
noncomputable def lift (φ : B →+* R) (ψ : C →+* R)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C))
    (hφ : Continuous φ) (hψ : Continuous ψ) : CompletedTensor A B C →+* R := by
  letI := (φ.comp (algebraMap A B)).toAlgebra
  let φ' : B →ₐ[A] R := { __ := φ, commutes' := fun _ ↦ rfl }
  let ψ' : C →ₐ[A] R :=
    { __ := ψ, commutes' := fun a ↦ (RingHom.congr_fun h a).symm }
  let f := (Algebra.TensorProduct.lift φ' ψ' fun _ _ ↦ Commute.all _ _).toRingHom
  apply Completion.extensionHom f
  apply (RingHom.continuous_tensorTopology_iff f).mpr
  constructor
  · exact hφ.congr fun b ↦ by simp [f, φ', ψ']
  · exact hψ.congr fun c ↦ by simp [f, φ', ψ']

private theorem lift_toCompletion_tmul (φ : B →+* R) (ψ : C →+* R)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C))
    (hφ : Continuous φ) (hψ : Continuous ψ) (b : B) (c : C) :
    lift φ ψ h hφ hψ (toCompletion A B C (b ⊗ₜ[A] c)) = φ b * ψ c := by
  rw [lift, toCompletion]
  exact (Completion.extensionHom_coe _ _ (b ⊗ₜ[A] c)).trans (by simp)

/-- The extension computes on the left coprojection. -/
@[simp] theorem lift_inl (φ : B →+* R) (ψ : C →+* R)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C))
    (hφ : Continuous φ) (hψ : Continuous ψ) (b : B) :
    lift φ ψ h hφ hψ (inl A B C b) = φ b := by
  simpa only [toCompletion_tmul, map_one, mul_one] using (lift_toCompletion_tmul φ ψ h hφ hψ b 1)

/-- The extension computes on the right coprojection. -/
@[simp] theorem lift_inr (φ : B →+* R) (ψ : C →+* R)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C))
    (hφ : Continuous φ) (hψ : Continuous ψ) (c : C) :
    lift φ ψ h hφ hψ (inr A B C c) = ψ c := by
  simpa only [toCompletion_tmul, map_one, one_mul] using (lift_toCompletion_tmul φ ψ h hφ hψ 1 c)

/-- The extension is continuous. -/
@[fun_prop] theorem continuous_lift (φ : B →+* R) (ψ : C →+* R)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C))
    (hφ : Continuous φ) (hψ : Continuous ψ) : Continuous (lift φ ψ h hφ hψ) :=
  Completion.continuous_extension

/-- The extension restricts to the prescribed left map. -/
@[simp] theorem lift_comp_inl (φ : B →+* R) (ψ : C →+* R)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C))
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    (lift φ ψ h hφ hψ).comp (inl A B C) = φ := by
  ext b
  simp

/-- The extension restricts to the prescribed right map. -/
@[simp] theorem lift_comp_inr (φ : B →+* R) (ψ : C →+* R)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C))
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    (lift φ ψ h hφ hψ).comp (inr A B C) = ψ := by
  ext c
  simp

/-- There is exactly one continuous map extending a compatible pair of continuous factor maps. -/
theorem existsUnique_lift (φ : B →+* R) (ψ : C →+* R)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C))
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    ∃! f : CompletedTensor A B C →+* R, Continuous f ∧
      f.comp (inl A B C) = φ ∧ f.comp (inr A B C) = ψ := by
  refine ⟨lift φ ψ h hφ hψ, ⟨continuous_lift φ ψ h hφ hψ, by simp, by simp⟩, ?_⟩
  rintro f ⟨hf, hfB, hfC⟩
  exact hom_ext hf (continuous_lift φ ψ h hφ hψ) (by simpa) (by simpa)

/-- The extension of an adic left map is adic. -/
theorem isAdicHom_lift (φ : B →+* R) (ψ : C →+* R)
    (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφa : IsAdicHom φ) :
    IsAdicHom (lift φ ψ h hφ hψ) :=
  IsAdicHom.of_comp ((lift_comp_inl φ ψ h hφ hψ).symm ▸ hφa) (continuous_inl A B C)
    (continuous_lift φ ψ h hφ hψ)

end CompletedTensor

end TauCeti.Huber

namespace TauCeti.Huber

section Multiplication

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [TopologicalSpace A]
  [IsTopologicalRing A] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
  [CompleteSpace B] [T0Space B] [IsAdicHom (algebraMap A B)]

namespace CompletedTensor

/-- The multiplication map `B ⊗̂_A B → B` of a complete Hausdorff algebra: the continuous extension
of `b ⊗ b' ↦ b * b'` to the completed tensor ring. -/
noncomputable def mulRingHom : CompletedTensor A B B →+* B :=
  lift (RingHom.id B) (RingHom.id B) rfl continuous_id continuous_id

/-- Multiplication is continuous. -/
@[fun_prop] theorem continuous_mulRingHom : Continuous (mulRingHom A B) :=
  continuous_lift ..

/-- Multiplication is the identity on the left factor. -/
@[simp] theorem mulRingHom_inl (b : B) : mulRingHom A B (inl A B B b) = b :=
  lift_inl ..

/-- Multiplication is the identity on the right factor. -/
@[simp] theorem mulRingHom_inr (b : B) : mulRingHom A B (inr A B B b) = b :=
  lift_inr ..

/-- On algebraic tensors, multiplication is Mathlib's multiplication map
`Algebra.TensorProduct.lmul'`. -/
@[simp] theorem mulRingHom_toCompletion (x : B ⊗[A] B) :
    mulRingHom A B (toCompletion A B B x) = Algebra.TensorProduct.lmul' A x := by
  induction x using TensorProduct.inductionOn with
  | tmul b c => simp
  | add x y hx hy => simp [hx, hy]

/-- Multiplication preserves the base algebra map. -/
@[simp] theorem mulRingHom_algebraMap (a : A) :
    mulRingHom A B (algebraMap A (CompletedTensor A B B) a) = algebraMap A B a := by
  rw [← inl_algebraMap, mulRingHom_inl]

variable {A B} in
/-- If `A → B` is surjective, the left coprojection `B → B ⊗̂_A B` is inverse to multiplication:
both coprojections agree, since every element of `B` comes from `A`. -/
theorem inl_mulRingHom_of_surjective (h : Function.Surjective (algebraMap A B))
    (x : CompletedTensor A B B) : inl A B B (mulRingHom A B x) = x := by
  have : (inl A B B).comp (mulRingHom A B) = RingHom.id _ := by
    refine hom_ext ((continuous_inl A B B).comp (continuous_mulRingHom A B)) continuous_id
      (by ext; simp) ?_
    ext b
    obtain ⟨a, rfl⟩ := h b
    simp
  exact RingHom.congr_fun this x

end CompletedTensor

end Multiplication

end TauCeti.Huber
