/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
public import TauCeti.RepresentationTheory.GKModule.PiTensorProduct.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.RepresentationTheory.GKModule.Schur
import TauCeti.RepresentationTheory.Tensor.Pi.Admissible

/-!
# Irreducible and admissible tensor products of `(𝔤, K)`-modules

Let a pair `(L, K)` map onto a finite product of pairs `(𝔤 i, G i)`, and let `M i` be a
`(𝔤 i, G i)`-module for each `i`. Then `(L, K)` acts on the tensor product of the `M i`
(`TauCeti.GKModule.ProductHom.tensor`). Over an algebraically closed field this tensor product is
irreducible and admissible exactly when every `M i` is.

For a reductive group over a number field the index set consists of the infinite places. So
irreducible admissible modules chosen at the infinite places tensor to an irreducible admissible
module for the archimedean group. Conversely, the factors in any factorization of such a module are
irreducible and admissible. They are unique up to isomorphism, which is proved in
`TauCeti.RepresentationTheory.GKModule.PiTensorProduct.Unique`.

Over a general field a tensor product of irreducible modules is irreducible if at most one of them
has endomorphisms other than the scalars. Two such factors cannot be allowed: for `L = 0` and the
circle group acting on `ℝ²` by rotations, the tensor square is reducible for the product of two
circle groups.

## Main statements

* `TauCeti.GKModule.ProductHom.isIrreducible_tensor`,
  `TauCeti.GKModule.ProductHom.isIrreducible_of_tensor`: irreducibility of the tensor product and of
  its factors.
* `TauCeti.GKModule.ProductHom.hasFiniteMultiplicities_tensor_iff`: a tensor product of nonzero
  modules is admissible exactly when its factors are.
* `TauCeti.GKModule.ProductHom.isIrreducible_and_hasFiniteMultiplicities_tensor_iff`: the
  equivalence for irreducible admissible modules over an algebraically closed field.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183.
-/

public section

noncomputable section

open Function TauCeti.PiTensorProduct
open scoped TensorProduct

namespace TauCeti.GKModule.ProductHom

variable {ι : Type*} [DecidableEq ι] {k K L : Type*} [Field k] [Monoid K] [LieRing L]
  [LieAlgebra k L] {G 𝔤 : ι → Type*} [∀ i, Monoid (G i)] [∀ i, LieRing (𝔤 i)]
  [∀ i, LieAlgebra k (𝔤 i)] {Ad : Representation k K L} {α : ∀ i, Representation k (G i) (𝔤 i)}
  (p : ProductHom Ad α)
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, LieRingModule (𝔤 i) (V i)] [∀ i, LieModule k (𝔤 i) (V i)]
  [Ad.IsLieAction] [∀ i, (α i).IsLieAction] {M : ∀ i, GKModule (α i) (V i)}

/-! ### Irreducibility -/

/-- The operators on the factor `i` which preserve a subspace `N` of the tensor product when they
act in the slot `i`. -/
private def slotStabilizer (N : Submodule k (⨂[k] i, V i)) (i : ι) :
    Submonoid (Module.End k (V i)) where
  carrier := {f | ∀ x ∈ N, PiTensorProduct.map (update (fun _ ↦ LinearMap.id) i f) x ∈ N}
  one_mem' x hx := by simpa [Module.End.one_eq_id, PiTensorProduct.map_id] using hx
  mul_mem' {f g} hf hg x hx := by
    have h : update (fun _ ↦ LinearMap.id) i (f * g) = fun j ↦
        (update (fun _ ↦ LinearMap.id) i f j : V j →ₗ[k] V j) ∘ₗ
          update (fun _ ↦ LinearMap.id) i g j := by
      funext j
      obtain rfl | hj := eq_or_ne j i <;> simp [*, Module.End.mul_eq_comp]
    rw [h, PiTensorProduct.map_comp]
    exact hf _ (hg x hx)

/-- The operators on the factor `i` that preserve `N`, as a representation on that factor. -/
private def slotRep (N : Submodule k (⨂[k] i, V i)) (i : ι) :
    Representation k (slotStabilizer N i) (V i) :=
  (slotStabilizer N i).subtype

private theorem slotRep_mk_apply {N : Submodule k (⨂[k] i, V i)} {i : ι} {f : Module.End k (V i)}
    (hf : f ∈ slotStabilizer N i) (v : V i) : slotRep N i ⟨f, hf⟩ v = f v :=
  rfl

/-- If the operators of the pair on an irreducible factor preserve `N`, then the operators that
preserve `N` act irreducibly on that factor. -/
private theorem isIrreducible_slotRep {N : Submodule k (⨂[k] i, V i)} {i : ι}
    (hρ : ∀ h, (M i).ρ h ∈ slotStabilizer N i)
    (hlie : ∀ Y, LieModule.toEnd k (𝔤 i) (V i) Y ∈ slotStabilizer N i)
    (hM : (M i).IsIrreducible) :
    (slotRep N i).IsIrreducible := by
  have := hM.nontrivial
  refine ⟨fun P ↦ ?_⟩
  have hP {f : Module.End k (V i)} (hf : f ∈ slotStabilizer N i) {v : V i}
      (hv : v ∈ P.toSubmodule) : f v ∈ P.toSubmodule := by
    rw [← slotRep_mk_apply hf]
    exact P.apply_mem_toSubmodule _ hv
  let Q : GKSubmodule (M i) :=
    { toLieSubmodule := { P.toSubmodule with
        lie_mem := fun {Y v} hv ↦ by
          rw [← LieModule.toEnd_apply_apply k]
          exact hP (hlie Y) hv }
      apply_mem := fun h v hv ↦ hP (hρ h) hv }
  have hQ (v : V i) : v ∈ Q ↔ v ∈ P := Iff.rfl
  refine (hM.eq_bot_or_eq_top Q).imp (fun h ↦ ?_) fun h ↦ ?_
  · ext v
    simp [← hQ, h]
  · ext v
    simp [← hQ, h]

/-- If the operators of the pair on a factor preserve `N` and the factor has only scalar
endomorphisms, then only scalars commute with all operators that preserve `N`. -/
private theorem algebraMap_intertwiningMap_slotRep_surjective
    {N : Submodule k (⨂[k] i, V i)} {i : ι}
    (hρ : ∀ h, (M i).ρ h ∈ slotStabilizer N i)
    (hlie : ∀ Y, LieModule.toEnd k (𝔤 i) (V i) Y ∈ slotStabilizer N i)
    (hEnd : ∀ f : (M i).Hom (M i), ∃ c : k, ∀ v, f v = c • v) :
    Surjective (algebraMap k (Representation.IntertwiningMap (slotRep N i) (slotRep N i))) := by
  intro f
  have hf {T : Module.End k (V i)} (hT : T ∈ slotStabilizer N i) (v : V i) : f (T v) = T (f v) := by
    rw [← slotRep_mk_apply hT, ← slotRep_mk_apply hT]
    exact f.isIntertwining _ _ _ v
  let F : (M i).Hom (M i) :=
    { f.toLinearMap with
      map_lie' := fun {Y v} ↦ by simpa using hf (hlie Y) v
      map_ρ := fun h v ↦ hf (hρ h) v }
  obtain ⟨c, hc⟩ := hEnd F
  refine ⟨c, ?_⟩
  ext v
  rw [Algebra.algebraMap_eq_smul_one]
  exact (hc v).symm

variable [Fintype ι]

/-- **Tensor products of irreducible modules are irreducible.** Let a pair map onto a finite product
of pairs. The tensor product of irreducible modules for the factors is an irreducible module for the
pair, if at most one of them has endomorphisms other than the scalars. -/
theorem isIrreducible_tensor (hc : Surjective p.compact) (hl : Surjective p.lie)
    (hM : ∀ i, (M i).IsIrreducible)
    (hEnd : {i | ¬ ∀ f : (M i).Hom (M i), ∃ c : k, ∀ v, f v = c • v}.Subsingleton) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).IsIrreducible := by
  let := p.lieRingModule V
  let := p.lieModule V
  have (i : ι) := (hM i).nontrivial
  have : Nontrivial (⨂[k] i, V i) := by
    choose v hv using fun i ↦ exists_ne (0 : V i)
    exact nontrivial_of_ne _ _ (PiTensorProduct.tprod_ne_zero hv)
  refine IsIrreducible.mk fun P hP ↦ ?_
  let N : Submodule k (⨂[k] i, V i) := P.toLieSubmodule.toSubmodule
  have hρ (i : ι) (h : G i) : (M i).ρ h ∈ slotStabilizer N i := fun x hx ↦ by
    obtain ⟨g, hg⟩ := hc (Pi.mulSingle i h)
    rw [← p.tensor_ρ_of_compact_eq_mulSingle M hg]
    exact P.apply_mem g hx
  have hlie (i : ι) (Y : 𝔤 i) : LieModule.toEnd k (𝔤 i) (V i) Y ∈ slotStabilizer N i :=
    fun x hx ↦ by
      obtain ⟨X, hX⟩ := hl (Pi.single i Y)
      rw [← p.lie_of_lie_eq_single hX]
      exact P.toLieSubmodule.lie_mem hx
  have hirr :=
    Representation.isIrreducible_piExternalTensor_of_algebraMap_intertwiningMap_surjective
      (slotRep N) (fun i ↦ isIrreducible_slotRep (hρ i) (hlie i) (hM i)) <| hEnd.anti fun i hi h ↦
      hi (algebraMap_intertwiningMap_slotRep_surjective (hρ i) (hlie i) h)
  let S : Subrepresentation (Representation.piExternalTensor (slotRep N)) :=
    { toSubmodule := N
      apply_mem_toSubmodule := fun f x hx ↦ by
        rw [Representation.piExternalTensor_apply]
        exact mapsTo_map_of_mapsTo_map_update (P := (N : Set (⨂[k] i, V i)))
          (fun i y hy ↦ (f i).property y hy) hx }
  have hS (x : ⨂[k] i, V i) : x ∈ S ↔ x ∈ P := Iff.rfl
  refine GKSubmodule.ext fun x ↦ ?_
  obtain h | h := eq_bot_or_eq_top S
  · exact absurd (GKSubmodule.ext fun y ↦ by simp [← hS, h]) hP
  · simp [← hS, h]

omit [∀ i, LieRingModule (𝔤 i) (V i)] [∀ i, LieModule k (𝔤 i) (V i)] in
/-- The tensors whose contractions to the slot `j` all lie in `P` are stable under a tensor product
of maps whose `j`-th factor preserves `P`. -/
private theorem map_mem_iInf_comap {j : ι} {P : Submodule k (V j)} {f : ∀ i, V i →ₗ[k] V i}
    (hf : ∀ v ∈ P, f j v ∈ P) {x : ⨂[k] i, V i}
    (hx : x ∈ ⨅ φ, P.comap (contractExcept φ j)) :
    PiTensorProduct.map f x ∈ ⨅ φ, P.comap (contractExcept φ j) := by
  simp only [Submodule.mem_iInf, Submodule.mem_comap, contractExcept_map] at hx ⊢
  exact fun φ ↦ hf _ (hx _)

/-- For a submodule `N` of the factor `j`, some submodule of the tensor product contains the pure
tensors with given nonzero entries outside the slot `j` exactly when their entry in the slot `j`
lies in `N`. -/
private theorem exists_submodule_tprod_update_mem_iff {j : ι} (N : GKSubmodule (M j))
    {v : ∀ i, V i} {φ : ∀ i, Module.Dual k (V i)}
    (hφ : ∏ i ∈ Finset.univ.erase j, φ i (v i) ≠ 0) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    ∃ Q : GKSubmodule (p.tensor M),
      ∀ w, PiTensorProduct.tprod k (update v j w) ∈ Q ↔ w ∈ N := by
  let := p.lieRingModule V
  let := p.lieModule V
  let S : Submodule k (⨂[k] i, V i) :=
    ⨅ φ, N.toLieSubmodule.toSubmodule.comap (contractExcept φ j)
  have hlie (X : L) {x : ⨂[k] i, V i} (hx : x ∈ S) : ⁅X, x⁆ ∈ S := by
    rw [p.lie_eq_sum_map_update]
    refine S.sum_mem fun i _ ↦ map_mem_iInf_comap (fun v hv ↦ ?_) hx
    obtain rfl | hi := eq_or_ne j i
    · rw [update_self]
      exact N.toLieSubmodule.lie_mem hv
    · rwa [update_of_ne hi]
  have hρ (g : K) {x : ⨂[k] i, V i} (hx : x ∈ S) : (p.tensor M).ρ g x ∈ S := by
    rw [tensor_ρ_apply]
    exact map_mem_iInf_comap (fun v hv ↦ N.apply_mem _ hv) hx
  refine ⟨⟨{ S with lie_mem := hlie _ }, hρ⟩, fun w ↦ ?_⟩
  have hS : PiTensorProduct.tprod k (update v j w) ∈ S ↔
      ∀ ψ : ∀ i, Module.Dual k (V i), (∏ i ∈ Finset.univ.erase j, ψ i (v i)) • w ∈ N := by
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap, LieSubmodule.mem_toSubmodule,
      GKSubmodule.mem_toLieSubmodule, contractExcept_tprod_update]
  exact hS.trans ⟨fun h ↦ (N.toLieSubmodule.toSubmodule.smul_mem_iff hφ).1 (h φ),
    fun hw ψ ↦ N.toLieSubmodule.toSubmodule.smul_mem _ hw⟩

/-- **The factors of an irreducible tensor product are irreducible.** Nothing is assumed about the
map to the product of pairs or about the endomorphisms of the factors. -/
theorem isIrreducible_of_tensor
    (h : letI := p.lieRingModule V
      letI := p.lieModule V
      (p.tensor M).IsIrreducible) (j : ι) : (M j).IsIrreducible := by
  let := p.lieRingModule V
  let := p.lieModule V
  obtain ⟨v, hv⟩ : ∃ v, PiTensorProduct.tprod k v ≠ (0 : ⨂[k] i, V i) := by
    have := h.nontrivial
    by_contra! h0
    exact top_ne_bot (PiTensorProduct.span_tprod_eq_top.symm.trans
      (Submodule.span_eq_bot.2 (by rintro _ ⟨v, rfl⟩; exact h0 v)))
  obtain ⟨φ, hφ⟩ := exists_contractExcept_ne_zero hv j
  rw [contractExcept_tprod] at hφ
  have : Nontrivial (V j) := nontrivial_of_ne _ _ (right_ne_zero_of_smul hφ)
  replace hφ := left_ne_zero_of_smul hφ
  refine IsIrreducible.mk fun N hN ↦ GKSubmodule.ext fun w ↦
    ⟨fun _ ↦ GKSubmodule.mem_top w, fun _ ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := p.exists_submodule_tprod_update_mem_iff N hφ
  obtain hbot | htop := h.eq_bot_or_eq_top Q
  · refine absurd (GKSubmodule.ext fun u ↦ ?_) hN
    rw [← hQ, hbot, GKSubmodule.mem_bot, GKSubmodule.mem_bot]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have := contractExcept_tprod_update φ j v u
      rw [h0, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left hφ
    · rw [h0]
      exact MultilinearMap.map_update_zero _ v j
  · rw [← hQ, htop]
    exact GKSubmodule.mem_top _

/-! ### Admissibility -/

/-- A tensor product of nonzero modules is admissible exactly when its factors are, for a pair whose
compact part maps onto the product of the compact parts. -/
theorem hasFiniteMultiplicities_tensor_iff [∀ i, Nontrivial (V i)] (hc : Surjective p.compact) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).ρ.HasFiniteMultiplicities ↔ ∀ i, (M i).ρ.HasFiniteMultiplicities := by
  rw [tensor_ρ, Representation.hasFiniteMultiplicities_comp_iff_of_surjective _ hc]
  exact Representation.hasFiniteMultiplicities_piExternalTensor_iff fun i ↦ (M i).isGFinite

/-- **Tensor products of admissible modules are admissible**, for a pair whose compact part maps
onto the product of the compact parts. -/
theorem hasFiniteMultiplicities_tensor (hc : Surjective p.compact)
    (hM : ∀ i, (M i).ρ.HasFiniteMultiplicities) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).ρ.HasFiniteMultiplicities := by
  by_cases hV : ∀ i, Nontrivial (V i)
  · exact (p.hasFiniteMultiplicities_tensor_iff hc).2 hM
  · -- If a factor is zero, then so is the tensor product.
    simp only [not_forall, not_nontrivial_iff_subsingleton] at hV
    obtain ⟨i, hi⟩ := hV
    have h0 (v : ∀ i, V i) : PiTensorProduct.tprod k v = 0 :=
      (PiTensorProduct.tprod k).map_coord_zero i (Subsingleton.elim _ _)
    have : Subsingleton (⨂[k] i, V i) :=
      subsingleton_of_forall_eq 0 fun x ↦ by
        induction x using PiTensorProduct.induction_on with
        | smul_tprod r v => rw [h0, smul_zero]
        | add x y hx hy => rw [hx, hy, add_zero]
    exact Representation.hasFiniteMultiplicities_of_finiteDimensional _

/-- **A tensor product is irreducible and admissible exactly when all its factors are**, over an
algebraically closed field and for a pair mapping onto the product of the pairs. -/
theorem isIrreducible_and_hasFiniteMultiplicities_tensor_iff [IsAlgClosed k]
    (hc : Surjective p.compact) (hl : Surjective p.lie) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).IsIrreducible ∧ (p.tensor M).ρ.HasFiniteMultiplicities ↔
      ∀ i, (M i).IsIrreducible ∧ (M i).ρ.HasFiniteMultiplicities := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨p.isIrreducible_tensor hc hl (fun i ↦ (h i).1) fun i hi ↦ ?_,
    p.hasFiniteMultiplicities_tensor hc fun i ↦ (h i).2⟩⟩
  · have hirr := p.isIrreducible_of_tensor h.1
    have (i : ι) := (hirr i).nontrivial
    exact ⟨hirr i, (p.hasFiniteMultiplicities_tensor_iff hc).1 h.2 i⟩
  · exact absurd (fun f ↦ (h i).1.exists_forall_apply_eq_smul (h i).2 f) hi

end TauCeti.GKModule.ProductHom
