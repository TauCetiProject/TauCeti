/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.LinearAlgebra.PiTensorProduct.Slot.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.LinearAlgebra.PiTensorProduct.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.PiTensorProduct.Map
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Density

/-!
# External tensor products over finite families

The product of monoids acts on the tensor product of a family of modules by acting in each
coordinate through its own representation. Over an algebraically closed field, the external
tensor product of a finite family of finite-dimensional irreducibles is irreducible
(`Representation.isIrreducible_piExternalTensor`). More generally, over any field and in any
dimension, it is enough that at most one of the irreducible factors has intertwining endomorphisms
other than the scalars
(`Representation.isIrreducible_piExternalTensor_of_algebraMap_intertwiningMap_surjective`). The
proof is modelled on that for two factors, `Representation.isIrreducible_externalTensor`, with
Jacobson density in the slots of the tensor product
(`Representation.IsIrreducible.map_update_mem_of_forall_mem`) in place of Burnside's theorem, which
needs finite dimension. The irreducible factors of an
external tensor product are unique up to equivalence
(`Representation.nonempty_equiv_piExternalTensor_iff`), over any field and in any dimension.

Factorwise equivariant equivalences induce an equivalence of external tensor products
(`Representation.Equiv.piExternalTensor`). For a finite family of finite free modules,
the external tensor product of the contragredients is equivalent to the contragredient
of the external tensor product (`Representation.piExternalTensorDualEquiv`).

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991),
  Exercise 2.36 for the two-factor case.
* P. Etingof et al., *Introduction to Representation Theory*, AMS (2011),
  Theorem 3.10.2(i) for the density argument.
-/

public section

open scoped TensorProduct

namespace Representation

variable {ι : Type*} {G V : ι → Type*}

section Semiring

variable [∀ i, Monoid (G i)]
variable {R : Type*} [CommSemiring R] [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- The external tensor product of a family of representations of possibly different monoids.
A tuple of monoid elements acts on the tensor product by its action in each factor. -/
noncomputable def piExternalTensor (ρ : ∀ i, Representation R (G i) (V i)) :
    Representation R (∀ i, G i) (⨂[R] i, V i) :=
  piTensorProduct fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)

/-- The external action is the diagonal action of the product monoid after pulling
each representation back along its coordinate projection. -/
theorem piExternalTensor_eq_piTensorProduct (ρ : ∀ i, Representation R (G i) (V i)) :
    piExternalTensor ρ = piTensorProduct (fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)) := by
  rfl

/-- The endomorphism associated to a tuple is the tensor of the component endomorphisms. -/
theorem piExternalTensor_apply (ρ : ∀ i, Representation R (G i) (V i)) (g : ∀ i, G i) :
    piExternalTensor ρ g = PiTensorProduct.map (fun i ↦ ρ i (g i)) := by
  simp [piExternalTensor, piTensorProduct_apply]

/-- The action of a tuple on a pure tensor is the tensor of the actions in its coordinates. -/
@[simp]
theorem piExternalTensor_apply_tprod (ρ : ∀ i, Representation R (G i) (V i))
    (g : ∀ i, G i) (v : ∀ i, V i) :
    piExternalTensor ρ g (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R fun i ↦ ρ i (g i) (v i) := by
  rw [piExternalTensor_apply, PiTensorProduct.map_tprod]

/-- The restriction of an external tensor product along a product of homomorphisms is the external
tensor product of the restrictions. -/
@[simp]
theorem piExternalTensor_comp_piMap {H : ι → Type*} [∀ i, Monoid (H i)]
    (ρ : ∀ i, Representation R (G i) (V i)) (φ : ∀ i, H i →* G i) :
    (piExternalTensor ρ).comp (MonoidHom.piMap φ) = piExternalTensor fun i ↦ (ρ i).comp (φ i) :=
  MonoidHom.ext fun g ↦ by simp [piExternalTensor_apply]

/-- An element of one factor acts on the external tensor product in the corresponding slot. -/
theorem piExternalTensor_mulSingle [DecidableEq ι] (ρ : ∀ i, Representation R (G i) (V i)) (j : ι)
    (g : G j) :
    piExternalTensor ρ (Pi.mulSingle j g) =
      PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j (ρ j g)) := by
  rw [piExternalTensor_apply]
  congr 1
  funext i
  obtain rfl | hi := eq_or_ne i j
  · simp
  · rw [Pi.mulSingle_eq_of_ne hi, map_one, Function.update_of_ne hi, Module.End.one_eq_id]

/-- The vectors of one factor as pure tensors: for vectors `v i` in the factors `i ≠ j`, the map
`w ↦ ⨂ₜ i, Function.update v j w i` intertwines `ρ j` with the restriction of the external tensor
product to `G j`. -/
noncomputable def piExternalTensorSlot [DecidableEq ι] (ρ : ∀ i, Representation R (G i) (V i))
    (v : ∀ i, V i) (j : ι) :
    IntertwiningMap (ρ j) ((piExternalTensor ρ).comp (MonoidHom.mulSingle G j)) :=
  ((PiTensorProduct.tprod R).toLinearMap v j).intertwiningMap_of_isIntertwiningMap _ _ fun g w ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.mulSingle_apply, MultilinearMap.toLinearMap_apply,
      MultilinearMap.toLinearMap_apply, piExternalTensor_apply_tprod]
    congr 1
    funext i
    obtain rfl | hi := eq_or_ne i j
    · simp
    · simp [hi]

/-- The slot map sends `w` to the pure tensor with entry `w` in the slot `j`. -/
@[simp]
theorem piExternalTensorSlot_apply [DecidableEq ι] (ρ : ∀ i, Representation R (G i) (V i))
    (v : ∀ i, V i) (j : ι) (w : V j) :
    piExternalTensorSlot ρ v j w = PiTensorProduct.tprod R (Function.update v j w) :=
  (rfl)

/-- Contracting all slots but `j` against linear forms `φ i` intertwines the restriction of the
external tensor product to `G j` with the factor `ρ j`. -/
noncomputable def piExternalTensorContract [Fintype ι] [DecidableEq ι]
    (ρ : ∀ i, Representation R (G i) (V i)) (φ : ∀ i, Module.Dual R (V i)) (j : ι) :
    IntertwiningMap ((piExternalTensor ρ).comp (MonoidHom.mulSingle G j)) (ρ j) :=
  (TauCeti.PiTensorProduct.contractExcept φ j).intertwiningMap_of_isIntertwiningMap _ _
    fun g x ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.mulSingle_apply, piExternalTensor_mulSingle,
        TauCeti.PiTensorProduct.contractExcept_map_update]

@[simp]
theorem piExternalTensorContract_apply [Fintype ι] [DecidableEq ι]
    (ρ : ∀ i, Representation R (G i) (V i)) (φ : ∀ i, Module.Dual R (V i)) (j : ι)
    (x : ⨂[R] i, V i) :
    piExternalTensorContract ρ φ j x = TauCeti.PiTensorProduct.contractExcept φ j x :=
  (rfl)

/-- In a tensor product basis the matrix entry of an external tensor product is the product of
the corresponding matrix entries in each factor. -/
theorem toMatrix_piExternalTensor [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ρ : ∀ i, Representation R (G i) (V i)) (b : ∀ i, Module.Basis (κ i) R (V i))
    (g : ∀ i, G i) (p q : ∀ i, κ i) :
    LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct b)
        (piExternalTensor ρ g) p q =
      ∏ i, LinearMap.toMatrix (b i) (b i) (ρ i (g i)) (p i) (q i) := by
  rw [piExternalTensor_apply, PiTensorProduct.toMatrix_map, Matrix.kroneckerPi_apply]

/-- Factorwise equivariant equivalences induce an equivalence of external tensor products. -/
noncomputable def Equiv.piExternalTensor {W : ι → Type*} [∀ i, AddCommMonoid (W i)]
    [∀ i, Module R (W i)] {ρ : ∀ i, Representation R (G i) (V i)}
    {σ : ∀ i, Representation R (G i) (W i)} (e : ∀ i, (ρ i).Equiv (σ i)) :
    (piExternalTensor ρ).Equiv (piExternalTensor σ) :=
  .mk (PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv) fun g ↦
    PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap,
        piExternalTensor_apply_tprod, PiTensorProduct.congr_tprod]
      exact congrArg (PiTensorProduct.tprod R)
        (funext fun i ↦ IntertwiningMap.isIntertwining (ρ i) (σ i)
          (e i).toIntertwiningMap (g i) (v i))

@[simp]
theorem Equiv.piExternalTensor_tprod {W : ι → Type*} [∀ i, AddCommMonoid (W i)]
    [∀ i, Module R (W i)] {ρ : ∀ i, Representation R (G i) (V i)}
    {σ : ∀ i, Representation R (G i) (W i)} (e : ∀ i, (ρ i).Equiv (σ i)) (v : ∀ i, V i) :
    Equiv.piExternalTensor e (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R (fun i ↦ e i (v i)) :=
  PiTensorProduct.congr_tprod _ _

end Semiring

section Dual

variable {R : Type*} [CommRing R] [Finite ι] [∀ i, Group (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, Module.Finite R (V i)] [∀ i, Module.Free R (V i)]

/-- The external tensor product of the contragredients is the contragredient of the external
tensor product for a finite family of finite free representations. -/
noncomputable def piExternalTensorDualEquiv (ρ : ∀ i, Representation R (G i) (V i)) :
    (piExternalTensor fun i ↦ (ρ i).dual).Equiv (piExternalTensor ρ).dual :=
  .mk PiTensorProduct.dualDistribEquiv fun g ↦ by
    let _ := Fintype.ofFinite ι
    refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
    refine PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ ?_
    simp [PiTensorProduct.dualDistribEquiv, LinearMap.compMultilinearMap_apply,
      Representation.dual_apply, Module.Dual.transpose_apply, piExternalTensor_apply_tprod]

/-- The tensor of functionals acts on a pure tensor by multiplying their evaluations. -/
@[simp]
theorem piExternalTensorDualEquiv_tprod_apply [Fintype ι]
    (ρ : ∀ i, Representation R (G i) (V i)) (f : ∀ i, Module.Dual R (V i)) (v : ∀ i, V i) :
    piExternalTensorDualEquiv ρ (PiTensorProduct.tprod R f) (PiTensorProduct.tprod R v) =
      ∏ i, f i (v i) :=
  PiTensorProduct.dualDistrib_apply f v

end Dual

section Field

open Function

variable [∀ i, Monoid (G i)]
variable {k : Type*} [Field k] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- **Density in one slot.** Let `σ` be an irreducible representation on `V j`, of any dimension,
whose intertwining endomorphisms are scalars. A subspace of `⨂ i, V i` which is stable under `σ`
acting in the slot `j` is stable under every endomorphism of `V j` acting in that slot. -/
theorem IsIrreducible.map_update_mem_of_forall_mem [DecidableEq ι] {H : Type*} [Monoid H] {j : ι}
    {σ : Representation k H (V j)} (hσ : σ.IsIrreducible)
    (hEnd : Surjective (algebraMap k (IntertwiningMap σ σ))) {N : Submodule k (⨂[k] i, V i)}
    (hN : ∀ h, ∀ x ∈ N, PiTensorProduct.map (update (fun _ ↦ LinearMap.id) j (σ h)) x ∈ N)
    (f : V j →ₗ[k] V j) {x : ⨂[k] i, V i} (hx : x ∈ N) :
    PiTensorProduct.map (update (fun _ ↦ LinearMap.id) j f) x ∈ N := by
  obtain ⟨s, hs⟩ := TauCeti.PiTensorProduct.exists_finset_map_update_eq j x
  obtain ⟨a, ha⟩ := hσ.exists_forall_mem_asAlgebraHom_apply_eq hEnd f s
  rw [← hs _ _ ha]
  clear ha
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [TauCeti.PiTensorProduct.map_eq_zero_of_eq_zero (k := j)]
  | add a b ha hb =>
    rw [map_add, PiTensorProduct.map_update_add, LinearMap.add_apply]
    exact N.add_mem ha hb
  | single h c =>
    rw [asAlgebraHom_single, PiTensorProduct.map_update_smul, LinearMap.smul_apply]
    exact N.smul_mem c (hN h x hx)

/-- **External tensor products of irreducibles are irreducible**, for a finite family of
irreducible representations of any dimension over any field, if at most one of them has
intertwining endomorphisms other than the scalars. Two such factors cannot be allowed: for the
rotation representation of the circle group on `ℝ²`, the external tensor square is reducible. -/
theorem isIrreducible_piExternalTensor_of_algebraMap_intertwiningMap_surjective [Finite ι]
    (ρ : ∀ i, Representation k (G i) (V i)) (hρ : ∀ i, (ρ i).IsIrreducible)
    (hEnd : {i | ¬ Surjective (algebraMap k (IntertwiningMap (ρ i) (ρ i)))}.Subsingleton) :
    (piExternalTensor ρ).IsIrreducible := by
  classical
  have := Fintype.ofFinite ι
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
  · exact isIrreducible_of_finrank_eq_one _ <| by
      rw [(PiTensorProduct.isEmptyEquiv ι).finrank_eq, Module.finrank_self]
  -- All endomorphisms of the factors other than `j` are scalars.
  obtain ⟨j, hj⟩ : ∃ j, ∀ i ≠ j, Surjective (algebraMap k (IntertwiningMap (ρ i) (ρ i))) := by
    by_cases h : ∃ j, ¬ Surjective (algebraMap k (IntertwiningMap (ρ j) (ρ j)))
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun i hi ↦ not_not.1 fun hi' ↦ hi (hEnd hi' hj)⟩
    · push Not at h
      exact ⟨i₀, fun i _ ↦ h i⟩
  have (i : ι) : Nontrivial (V i) := (hρ i).nontrivial
  choose v₀ hv₀ using fun i ↦ exists_ne (0 : V i)
  have : Nontrivial (⨂[k] i, V i) := nontrivial_of_ne _ _ (PiTensorProduct.tprod_ne_zero hv₀)
  refine ⟨fun N ↦ (eq_or_ne N ⊥).imp_right fun hN ↦ ?_⟩
  obtain ⟨x, hxN, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h : N.toSubmodule = ⊥ ↦
    hN (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  have hslot (i : ι) (g : G i) (y : ⨂[k] i, V i) (hy : y ∈ N.toSubmodule) :
      PiTensorProduct.map (update (fun _ ↦ LinearMap.id) i (ρ i g)) y ∈ N.toSubmodule := by
    rw [← piExternalTensor_mulSingle]
    exact N.apply_mem_toSubmodule _ hy
  -- Contract all slots of `x` but `j`. By density `N` contains the pure tensors with the resulting
  -- vector `u` in the slot `j` and arbitrary other entries.
  obtain ⟨φ, hφ⟩ := TauCeti.PiTensorProduct.exists_contractExcept_ne_zero hx j
  have hu (v : ∀ i, V i) : PiTensorProduct.tprod k
      (update v j (TauCeti.PiTensorProduct.contractExcept φ j x)) ∈ N.toSubmodule := by
    rw [← TauCeti.PiTensorProduct.map_update_smulRight]
    refine TauCeti.PiTensorProduct.mapsTo_map_of_mapsTo_map_update
      (P := (N.toSubmodule : Set (⨂[k] i, V i))) (fun i y hy ↦ ?_) hxN
    obtain rfl | hi := eq_or_ne i j
    · simpa [PiTensorProduct.map_id] using hy
    · exact (hρ i).map_update_mem_of_forall_mem (hj i hi) (hslot i) _ hy
  refine Subrepresentation.toSubmodule_injective ?_
  rw [Subrepresentation.toSubmodule_top, eq_top_iff, ← PiTensorProduct.span_tprod_eq_top,
    Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  -- As `ρ j` is irreducible and `N` allows the entry `u ≠ 0` in the slot `j`, it allows any other.
  have := (piExternalTensorSlot ρ v j).apply_mem_of_apply_mem
    (P := N.res (MonoidHom.mulSingle G j)) hφ (by simpa using hu v) (v j)
  simpa using this

/-- Over an algebraically closed field, the external tensor product of a finite family of
finite-dimensional irreducible representations is irreducible. -/
theorem isIrreducible_piExternalTensor [Finite ι] [∀ i, FiniteDimensional k (V i)] [IsAlgClosed k]
    (ρ : ∀ i, Representation k (G i) (V i)) (hρ : ∀ i, (ρ i).IsIrreducible) :
    (piExternalTensor ρ).IsIrreducible :=
  isIrreducible_piExternalTensor_of_algebraMap_intertwiningMap_surjective ρ hρ fun _ hi ↦
    absurd IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective hi

section Factors

variable [Finite ι]

/-- The slot map at `j` is injective if the vectors in the other slots are nonzero, for projective
modules over an integral domain. -/
theorem piExternalTensorSlot_injective [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module.Projective R (V i)] (ρ : ∀ i, Representation R (G i) (V i))
    {v : ∀ i, V i} {j : ι} (hv : ∀ i ≠ j, v i ≠ 0) :
    Function.Injective (piExternalTensorSlot ρ v j) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  rw [piExternalTensorSlot_apply] at hw
  obtain ⟨i, hi⟩ := PiTensorProduct.tprod_eq_zero_iff.1 hw
  obtain rfl | hij := eq_or_ne i j
  · simpa using hi
  · exact absurd (by simpa [hij] using hi) (hv i hij)

/-- **The irreducible constituents of one factor.** An irreducible representation of `G j` which
maps nontrivially to the restriction of an external tensor product to `G j` is equivalent to the
factor `σ j`, if that is irreducible. -/
theorem IsIrreducible.nonempty_equiv_of_piExternalTensor_comp_mulSingle [DecidableEq ι]
    {U : Type*} [AddCommGroup U] [Module k U] {j : ι} {τ : Representation k (G j) U}
    [τ.IsIrreducible] {σ : ∀ i, Representation k (G i) (V i)} [(σ j).IsIrreducible]
    {T : IntertwiningMap τ ((piExternalTensor σ).comp (MonoidHom.mulSingle G j))} (hT : T ≠ 0) :
    Nonempty (τ.Equiv (σ j)) := by
  have := Fintype.ofFinite ι
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hT
  obtain ⟨φ, hφ⟩ :=
    TauCeti.PiTensorProduct.exists_contractExcept_ne_zero (x := T u) (by simpa using hu) j
  refine nonempty_equiv_of_ne_zero ((piExternalTensorContract σ φ j).comp T) fun h ↦ hφ ?_
  simpa using DFunLike.congr_fun h u

variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {ρ : ∀ i, Representation k (G i) (V i)} {σ : ∀ i, Representation k (G i) (W i)}

/-- **The factors of an external tensor product are unique.** If the external tensor products of two
finite families over a field are nonzero and equivalent, then the factors at `j` are equivalent if
they are irreducible. Nothing is assumed about dimensions or the other factors. -/
theorem Equiv.nonempty_equiv_of_piExternalTensor [Nontrivial (⨂[k] i, V i)]
    (e : (Representation.piExternalTensor ρ).Equiv (Representation.piExternalTensor σ))
    (j : ι) [(ρ j).IsIrreducible] [(σ j).IsIrreducible] : Nonempty ((ρ j).Equiv (σ j)) := by
  classical
  obtain ⟨v, hv⟩ := PiTensorProduct.exists_tprod_ne_zero k V
  refine IsIrreducible.nonempty_equiv_of_piExternalTensor_comp_mulSingle (τ := ρ j) (σ := σ)
    (T := (e.toIntertwiningMap.res (MonoidHom.mulSingle G j)).comp (piExternalTensorSlot ρ v j))
    fun h ↦ hv ?_
  have := DFunLike.congr_fun h (v j)
  simpa using this

/-- External tensor products of two finite families of irreducible representations over a field are
equivalent exactly when their factors are. -/
theorem nonempty_equiv_piExternalTensor_iff [∀ i, (ρ i).IsIrreducible]
    [∀ i, (σ i).IsIrreducible] :
    Nonempty ((piExternalTensor ρ).Equiv (piExternalTensor σ)) ↔
      ∀ i, Nonempty ((ρ i).Equiv (σ i)) := by
  refine ⟨fun ⟨e⟩ i ↦ ?_, fun h ↦ ⟨.piExternalTensor fun i ↦ (h i).some⟩⟩
  have (i : ι) : Nontrivial (V i) := IsIrreducible.nontrivial (ρ := ρ i) inferInstance
  choose v hv using fun i ↦ exists_ne (0 : V i)
  have : Nontrivial (⨂[k] i, V i) :=
    nontrivial_of_ne _ _ (PiTensorProduct.tprod_ne_zero (R := k) hv)
  exact e.nonempty_equiv_of_piExternalTensor i

end Factors

end Field

end Representation
