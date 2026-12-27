/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Idempotents
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Filtration.GenEigenspace
import TauCeti.Algebra.Module.Submodule.Lattice
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# Adams weights

Let `A` be an abelian group with additive operators `ψᵏ`, `k ≥ 1`, such as the Adams operations of
a λ-ring or of a nonunital λ-algebra. The *weight `i` subspace* of `A_ℚ = ℚ ⊗ A` consists of the
elements on which every `ψᵏ` acts as multiplication by `kⁱ`.

Suppose that the operators commute and that `A` has a decreasing filtration `F⁰ = A ⊇ F¹ ⊇ ⋯` such
that `ψᵏ` acts on `Fⁿ / Fⁿ⁺¹` as multiplication by `kⁿ` (`TauCeti.IsAdamsFiltration`). An example
is the γ-filtration of a special λ-ring with an augmentation onto a λ-ring on which every `ψᵏ`,
`k ≥ 1`, is the identity. If some step `Fᵇ` is torsion, then `A_ℚ` is the direct sum of its weight
subspaces, of which only those of weight less than `b` are nonzero, and `Fⁿ_ℚ` is the sum of those
of weight at least `n`. For every `k ≥ 2`, the subspace of weight `i` is then already the eigenspace
of the single operator `ψᵏ` for `kⁱ`, so these eigenspaces do not depend on `k`.

If `A_ℚ` is the sum of its weight subspaces, the projections onto them are the *Lagrange projectors*
`πᵢ = ∏ (ψᵏ - kʲ) / (kⁱ - kʲ)`, where `k ≥ 2` and `j ≠ i` runs over a finite set of indices that
contains the weights of `A`. They depend neither on `k` nor on that set.

Weights add under every pairing that is compatible with the operators
(`TauCeti.apply_mem_adamsWeightSpace_add`).

Everything applies to a subgroup `J ⊆ A` stable under the operators, with the filtration `J ∩ Fⁿ`
(`TauCeti.IsAdamsFiltration.comap`), of which only a step `J ∩ Fᵇ` has to be torsion.

## Main definitions

* `TauCeti.adamsWeightSpace`: the subspace of `ℚ ⊗ A` of weight `i`.
* `TauCeti.IsAdamsFiltration`: filtrations on whose `n`th graded piece `ψᵏ` acts as `kⁿ`.
* `TauCeti.adamsWeightProjector`: the Lagrange projectors.

## Main results

* `TauCeti.apply_mem_adamsWeightSpace_add`: pairings compatible with the operators add weights.

For an Adams filtration of which some step is torsion:

* `TauCeti.IsAdamsFiltration.eigenspace_eq_adamsWeightSpace`: for `k ≥ 2` the eigenspace of `ψᵏ`
  for `kⁱ` is the subspace of weight `i`.
* `TauCeti.IsAdamsFiltration.isInternal_adamsWeightSpace`: the weight decomposition.
* `TauCeti.IsAdamsFiltration.baseChange_eq_iSup_adamsWeightSpace`: `Fⁿ_ℚ` is the sum of the
  subspaces of weight at least `n`.

If the weight subspaces span `ℚ ⊗ A`:

* `TauCeti.isProj_adamsWeightProjector`,
  `TauCeti.completeOrthogonalIdempotents_adamsWeightProjector` and
  `TauCeti.adamsWeightProjector_eq`: the Lagrange projectors are the projections of the weight
  decomposition, and they are independent of the choices.

## References

* C. A. Weibel, *The K-book*, Theorem II.4.10 and Theorem IV.5.11.
* H. Gillet and C. Soulé, *Filtrations on higher algebraic K-theory*, Proposition 8.
-/

public noncomputable section

open Module.End Polynomial
open scoped TensorProduct

namespace TauCeti

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-! ### Weight subspaces -/

/-- The **subspace of weight `i`** of the rationalization of an abelian group with operators `ψᵏ`:
the elements on which `ψᵏ` acts as multiplication by `kⁱ` for every `k ≥ 1`. The operator `ψ⁰` is
ignored. -/
def adamsWeightSpace (ψ : ℕ → A →+ A) (i : ℕ) : Submodule ℚ (ℚ ⊗[ℤ] A) :=
  ⨅ (k : ℕ) (_ : k ≠ 0), eigenspace ((ψ k).toIntLinearMap.baseChange ℚ) ((k : ℚ) ^ i)

variable {ψ : ℕ → A →+ A} {ψ' : ℕ → B →+ B} {i j k n : ℕ}

theorem mem_adamsWeightSpace_iff {x : ℚ ⊗[ℤ] A} : x ∈ adamsWeightSpace ψ i ↔
    ∀ k : ℕ, k ≠ 0 → (ψ k).toIntLinearMap.baseChange ℚ x = (k : ℚ) ^ i • x := by
  simp [adamsWeightSpace, Submodule.mem_iInf]

/-- If `ψᵏ a = kⁱ a` for every `k ≥ 1`, then `q ⊗ a` has weight `i`. -/
theorem tmul_mem_adamsWeightSpace (q : ℚ) {a : A} (ha : ∀ k ≠ 0, ψ k a = k ^ i • a) :
    q ⊗ₜ a ∈ adamsWeightSpace ψ i :=
  mem_adamsWeightSpace_iff.2 fun k hk ↦ by
    rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, ha k hk,
      TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow]

/-- If every `ψᵏ`, `k ≥ 1`, is multiplication by `kⁱ`, then the whole rationalization has
weight `i`. -/
theorem adamsWeightSpace_eq_top (h : ∀ k ≠ 0, ∀ a, ψ k a = k ^ i • a) :
    adamsWeightSpace ψ i = ⊤ :=
  Submodule.eq_top_iff'.2 fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul q a => exact tmul_mem_adamsWeightSpace q fun k hk ↦ h k hk a
    | add x y hx hy => exact add_mem hx hy

theorem adamsWeightSpace_le_eigenspace (hk : k ≠ 0) (i : ℕ) :
    adamsWeightSpace ψ i ≤ eigenspace ((ψ k).toIntLinearMap.baseChange ℚ) ((k : ℚ) ^ i) :=
  iInf₂_le k hk

private theorem injective_natCast_pow (hk : 2 ≤ k) :
    Function.Injective fun i : ℕ ↦ (k : ℚ) ^ i :=
  pow_right_injective₀ (by positivity) (by exact_mod_cast (by omega : k ≠ 1))

/-- Subspaces of different weights are independent. -/
theorem iSupIndep_adamsWeightSpace (ψ : ℕ → A →+ A) : iSupIndep (adamsWeightSpace ψ) :=
  ((eigenspaces_iSupIndep ((ψ 2).toIntLinearMap.baseChange ℚ)).comp
    (injective_natCast_pow le_rfl)).mono fun i ↦ by
      simpa using adamsWeightSpace_le_eigenspace (ψ := ψ) two_ne_zero i

section Functoriality

variable {f : B →+ A} (hf : ∀ k ≠ 0, ∀ b, f (ψ' k b) = ψ k (f b))
include hf

private theorem baseChange_apply_comm (hk : k ≠ 0) (x : ℚ ⊗[ℤ] B) :
    f.toIntLinearMap.baseChange ℚ ((ψ' k).toIntLinearMap.baseChange ℚ x) =
      (ψ k).toIntLinearMap.baseChange ℚ (f.toIntLinearMap.baseChange ℚ x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp]
  congr 2
  ext b
  exact hf k hk b

/-- Homomorphisms that commute with the operators preserve weights. -/
theorem adamsWeightSpace_le_comap (i : ℕ) : adamsWeightSpace ψ' i ≤
    (adamsWeightSpace ψ i).comap (f.toIntLinearMap.baseChange ℚ) := fun x hx ↦
  mem_adamsWeightSpace_iff.2 fun k hk ↦ by
    rw [← baseChange_apply_comm hf hk, mem_adamsWeightSpace_iff.1 hx k hk, map_smul]

/-- The subspace of weight `i` of a subgroup stable under the operators, or of the source of any
injective homomorphism that commutes with them, is the preimage of that of the ambient group. -/
theorem comap_adamsWeightSpace (hinj : Function.Injective f) (i : ℕ) :
    (adamsWeightSpace ψ i).comap (f.toIntLinearMap.baseChange ℚ) = adamsWeightSpace ψ' i := by
  refine le_antisymm (fun x hx ↦ mem_adamsWeightSpace_iff.2 fun k hk ↦ ?_)
    (adamsWeightSpace_le_comap hf i)
  refine Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) f.toIntLinearMap hinj ?_
  have h := mem_adamsWeightSpace_iff.1 hx k hk
  rw [← baseChange_apply_comm hf hk, ← map_smul] at h
  simpa only [LinearMap.baseChange_eq_lTensor] using h

end Functoriality

/-- **Pairings add weights.** Let `μ : A × B → C` be a pairing with `ψᵏ (μ a b) = μ (ψᵏ a) (ψᵏ b)`
for `k ≥ 1`, and let `β` be its `ℚ`-bilinear extension to the rationalizations. Then `β` sends
elements of weights `i` and `j` to an element of weight `i + j`. For a ring, `β` can be the
multiplication of `ℚ ⊗ A`; for a `ℤ`-bilinear `μ` in general, it can be
`(LinearMap.baseChangeHom ℤ ℚ B C ∘ₗ μ).liftBaseChange ℚ`. -/
theorem apply_mem_adamsWeightSpace_add {C : Type*} [AddCommGroup C] {φ : ℕ → C →+ C}
    {μ : A → B → C} {β : ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] B →ₗ[ℚ] ℚ ⊗[ℤ] C}
    (hβ : ∀ a b, β (1 ⊗ₜ a) (1 ⊗ₜ b) = 1 ⊗ₜ μ a b)
    (hμ : ∀ k ≠ 0, ∀ a b, φ k (μ a b) = μ (ψ k a) (ψ' k b)) {x : ℚ ⊗[ℤ] A} {y : ℚ ⊗[ℤ] B}
    (hx : x ∈ adamsWeightSpace ψ i) (hy : y ∈ adamsWeightSpace ψ' j) :
    β x y ∈ adamsWeightSpace φ (i + j) := by
  refine mem_adamsWeightSpace_iff.2 fun k hk ↦ ?_
  have h : β.compr₂ ((φ k).toIntLinearMap.baseChange ℚ) =
      β.compl₁₂ ((ψ k).toIntLinearMap.baseChange ℚ) ((ψ' k).toIntLinearMap.baseChange ℚ) := by
    ext a b
    simp [hβ, hμ k hk]
  have hxy := LinearMap.congr_fun₂ h x y
  rwa [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mem_adamsWeightSpace_iff.1 hx k hk,
    mem_adamsWeightSpace_iff.1 hy k hk, LinearMap.map_smul₂, map_smul, smul_smul,
    ← pow_add] at hxy

/-! ### The Lagrange projectors -/

/-- The **Lagrange projector** `∏ (ψᵏ - kʲ) / (kⁱ - kʲ)`, over the `j ∈ s` other than `i`. If
`ℚ ⊗ A` is the sum of its weight subspaces, `s` contains all the weights and `k ≥ 2`, it is the
projection onto the subspace of weight `i`; see `TauCeti.isProj_adamsWeightProjector`. -/
def adamsWeightProjector (ψ : ℕ → A →+ A) (k : ℕ) (s : Finset ℕ) (i : ℕ) :
    Module.End ℚ (ℚ ⊗[ℤ] A) :=
  aeval ((ψ k).toIntLinearMap.baseChange ℚ) (Lagrange.basis s (fun j ↦ (k : ℚ) ^ j) i)

theorem adamsWeightProjector_def (ψ : ℕ → A →+ A) (k : ℕ) (s : Finset ℕ) (i : ℕ) :
    adamsWeightProjector ψ k s i =
      aeval ((ψ k).toIntLinearMap.baseChange ℚ) (Lagrange.basis s (fun j ↦ (k : ℚ) ^ j) i) :=
  (rfl)

variable {s t : Finset ℕ} {x : ℚ ⊗[ℤ] A}

private theorem adamsWeightProjector_apply (hk : k ≠ 0) (hx : x ∈ adamsWeightSpace ψ j) :
    adamsWeightProjector ψ k s i x =
      (Lagrange.basis s (fun j ↦ (k : ℚ) ^ j) i).eval ((k : ℚ) ^ j) • x :=
  aeval_apply_of_mem_apply_eq_smul (mem_adamsWeightSpace_iff.1 hx k hk)

theorem adamsWeightProjector_apply_of_mem (hk : 2 ≤ k) (hx : x ∈ adamsWeightSpace ψ i) :
    adamsWeightProjector ψ k s i x = x := by
  rw [adamsWeightProjector_apply (by omega) hx, ← Lagrange.basis_insert_self,
    Lagrange.eval_basis_self (v := fun j ↦ (k : ℚ) ^ j) (injective_natCast_pow hk).injOn
      (Finset.mem_insert_self i s), one_smul]

theorem adamsWeightProjector_apply_of_mem_of_ne (hk : k ≠ 0) (hj : j ∈ s) (hij : i ≠ j)
    (hx : x ∈ adamsWeightSpace ψ j) : adamsWeightProjector ψ k s i x = 0 := by
  rw [adamsWeightProjector_apply hk hx,
    Lagrange.eval_basis_of_ne (v := fun j ↦ (k : ℚ) ^ j) hij hj, zero_smul]

/-- Homomorphisms that commute with the operators commute with the Lagrange projectors. -/
theorem baseChange_adamsWeightProjector_apply {f : B →+ A}
    (hf : ∀ k ≠ 0, ∀ b, f (ψ' k b) = ψ k (f b)) (hk : k ≠ 0) (s : Finset ℕ) (i : ℕ)
    (x : ℚ ⊗[ℤ] B) : f.toIntLinearMap.baseChange ℚ (adamsWeightProjector ψ' k s i x) =
      adamsWeightProjector ψ k s i (f.toIntLinearMap.baseChange ℚ x) :=
  (LinearMap.congr_fun (aeval_comp_of_comp_eq (f := f.toIntLinearMap.baseChange ℚ)
    (LinearMap.ext fun x ↦ (baseChange_apply_comm hf hk x).symm)
    (Lagrange.basis s (fun j ↦ (k : ℚ) ^ j) i)) x).symm

section Projector

variable (htop : ⨆ i, adamsWeightSpace ψ i = ⊤)
include htop

/-- If `ℚ ⊗ A` is the sum of its weight subspaces, the Lagrange projector does not depend on
`k ≥ 2`, nor on the finite set `s`, as long as `s` contains all the weights. -/
theorem adamsWeightProjector_eq (hs : ∀ j ∉ s, adamsWeightSpace ψ j = ⊥)
    (ht : ∀ j ∉ t, adamsWeightSpace ψ j = ⊥) (hk : 2 ≤ k) {l : ℕ} (hl : 2 ≤ l) (i : ℕ) :
    adamsWeightProjector ψ k s i = adamsWeightProjector ψ l t i := by
  refine Submodule.hom_ext_of_iSup_eq_top htop fun j x hx ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · rw [adamsWeightProjector_apply_of_mem hk hx, adamsWeightProjector_apply_of_mem hl hx]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hmem {s : Finset ℕ} (hs : ∀ j ∉ s, adamsWeightSpace ψ j = ⊥) : j ∈ s :=
    by_contra fun hj ↦ hx0 (by simpa [hs j hj] using hx)
  rw [adamsWeightProjector_apply_of_mem_of_ne (by omega) (hmem hs) hij hx,
    adamsWeightProjector_apply_of_mem_of_ne (by omega) (hmem ht) hij hx]

/-- If `ℚ ⊗ A` is the sum of its weight subspaces and `s` contains all the weights, the Lagrange
projector is a projection onto the subspace of weight `i`. By
`TauCeti.adamsWeightProjector_apply_of_mem_of_ne` it kills the other weight subspaces. -/
theorem isProj_adamsWeightProjector (hs : ∀ j ∉ s, adamsWeightSpace ψ j = ⊥) (hk : 2 ≤ k)
    (i : ℕ) : LinearMap.IsProj (adamsWeightSpace ψ i) (adamsWeightProjector ψ k s i) where
  map_mem x := by
    have hx : x ∈ ⨆ i, adamsWeightSpace ψ i := htop ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem j x hx =>
      rcases eq_or_ne i j with rfl | hij
      · rwa [adamsWeightProjector_apply_of_mem hk hx]
      by_cases hj : j ∈ s
      · rw [adamsWeightProjector_apply_of_mem_of_ne (by omega) hj hij hx]
        exact zero_mem _
      · simp_all
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  map_id x hx := adamsWeightProjector_apply_of_mem hk hx

/-- If `ℚ ⊗ A` is the sum of its weight subspaces and `s` contains all the weights, the Lagrange
projectors for `i ∈ s` are orthogonal idempotents with sum `1`. -/
theorem completeOrthogonalIdempotents_adamsWeightProjector
    (hs : ∀ j ∉ s, adamsWeightSpace ψ j = ⊥) (hk : 2 ≤ k) :
    CompleteOrthogonalIdempotents fun i : s ↦ adamsWeightProjector ψ k s i where
  idem i := (isProj_adamsWeightProjector htop hs hk i).isIdempotentElem
  ortho i j hij := LinearMap.ext fun x ↦ adamsWeightProjector_apply_of_mem_of_ne (by omega)
    j.property (Subtype.coe_ne_coe.2 hij) ((isProj_adamsWeightProjector htop hs hk j).map_mem x)
  complete := by
    refine Submodule.hom_ext_of_iSup_eq_top htop fun j x hx ↦ ?_
    by_cases hj : j ∈ s
    · rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hij ↦
        adamsWeightProjector_apply_of_mem_of_ne (by omega) hj (fun h ↦ hij (Subtype.ext h)) hx)
        (by simp), adamsWeightProjector_apply_of_mem hk hx, one_eq_id, LinearMap.id_apply]
    · simp_all

end Projector

/-! ### Filtrations with weights on the graded pieces -/

/-- A decreasing filtration `F⁰ = A ⊇ F¹ ⊇ ⋯` of an abelian group with commuting operators `ψᵏ`,
`k ≥ 1`, is an **Adams filtration** if `ψᵏ` acts on `Fⁿ / Fⁿ⁺¹` as multiplication by `kⁿ`. The main
example is the γ-filtration of a special λ-ring with an augmentation onto a λ-ring on which every
`ψᵏ`, `k ≥ 1`, is the identity, such as a binomial ring. -/
structure IsAdamsFiltration (ψ : ℕ → A →+ A) (F : ℕ → AddSubgroup A) : Prop where
  /-- The filtration is decreasing. -/
  antitone : Antitone F
  /-- The filtration starts with the whole group. -/
  zero_eq_top : F 0 = ⊤
  /-- The operators commute. -/
  apply_comm {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) (x : A) : ψ k (ψ l x) = ψ l (ψ k x)
  /-- `ψᵏ` is multiplication by `kⁿ` on the `n`th graded piece. -/
  apply_sub_pow_smul_mem {k n : ℕ} (hk : k ≠ 0) {x : A} (hx : x ∈ F n) :
    ψ k x - k ^ n • x ∈ F (n + 1)

namespace IsAdamsFiltration

variable {F : ℕ → AddSubgroup A} (h : IsAdamsFiltration ψ F)
include h

/-- The operators of an Adams filtration preserve it. -/
theorem apply_mem (hk : k ≠ 0) {x : A} (hx : x ∈ F n) : ψ k x ∈ F n :=
  (Submodule.sub_mem_iff_left (AddSubgroup.toIntSubmodule (F n)) (nsmul_mem hx _)).1
    (h.antitone n.le_succ (h.apply_sub_pow_smul_mem hk hx))

/-- The preimage of an Adams filtration under an injective homomorphism that commutes with the
operators is an Adams filtration. For the inclusion of a subgroup `J` stable under the operators,
it is the induced filtration `J ∩ Fⁿ`. -/
theorem comap {f : B →+ A} (hinj : Function.Injective f)
    (hf : ∀ k ≠ 0, ∀ b, f (ψ' k b) = ψ k (f b)) :
    IsAdamsFiltration ψ' fun n ↦ (F n).comap f where
  antitone _ _ hmn := AddSubgroup.comap_mono (h.antitone hmn)
  zero_eq_top := by simp [h.zero_eq_top]
  apply_comm hk hl x := hinj (by simp only [hf _ hk, hf _ hl, h.apply_comm hk hl])
  apply_sub_pow_smul_mem hk x hx := by
    simpa [AddSubgroup.mem_comap, hf _ hk] using h.apply_sub_pow_smul_mem hk hx

/-! The rationalization of an Adams filtration satisfies the hypotheses of
`Module.End.eq_iSup_eigenspace_of_apply_sub_smul_mem`. -/

private theorem baseChange_zero : (AddSubgroup.toIntSubmodule (F 0)).baseChange ℚ = ⊤ := by
  rw [h.zero_eq_top, map_top, Submodule.baseChange_top]

private theorem baseChange_apply_sub_smul_mem (hk : k ≠ 0) (n : ℕ) (x : ℚ ⊗[ℤ] A)
    (hx : x ∈ (AddSubgroup.toIntSubmodule (F n)).baseChange ℚ) :
    (ψ k).toIntLinearMap.baseChange ℚ x - (k : ℚ) ^ n • x ∈
      (AddSubgroup.toIntSubmodule (F (n + 1))).baseChange ℚ := by
  suffices hle : (AddSubgroup.toIntSubmodule (F n)).baseChange ℚ ≤
      ((AddSubgroup.toIntSubmodule (F (n + 1))).baseChange ℚ).comap
        ((ψ k).toIntLinearMap.baseChange ℚ - (k : ℚ) ^ n • 1) by simpa using hle hx
  refine Submodule.baseChange_le_iff_le_comap.2 fun a ha ↦ ?_
  have := Submodule.tmul_mem_baseChange_of_mem (1 : ℚ)
    ((AddSubgroup.mem_toIntSubmodule _ _).2
      (h.apply_sub_pow_smul_mem hk ((AddSubgroup.mem_toIntSubmodule _ _).1 ha)))
  simpa [TensorProduct.tmul_sub, ← Nat.cast_smul_eq_nsmul ℚ] using this

private theorem commute_baseChange (hk : k ≠ 0) {l : ℕ} (hl : l ≠ 0) :
    Commute ((ψ k).toIntLinearMap.baseChange ℚ) ((ψ l).toIntLinearMap.baseChange ℚ) :=
  LinearMap.ext fun x ↦ (baseChange_apply_comm (fun _ hl ↦ h.apply_comm hk hl) hl x)

variable {b : ℕ} (hb : ∀ x ∈ F b, IsOfFinAddOrder x)
include hb

/-- If a step of the filtration is torsion, then for every `k ≥ 2` the eigenspace of `ψᵏ` for `kⁱ`
is the subspace of weight `i`. In particular it does not depend on `k`. -/
theorem eigenspace_eq_adamsWeightSpace (hk : 2 ≤ k) (i : ℕ) :
    eigenspace ((ψ k).toIntLinearMap.baseChange ℚ) ((k : ℚ) ^ i) = adamsWeightSpace ψ i := by
  have hk0 : k ≠ 0 := by omega
  have hu {i j : ℕ} (hij : i ≠ j) : IsUnit ((k : ℚ) ^ i - (k : ℚ) ^ j) :=
    (sub_ne_zero.2 ((injective_natCast_pow hk).ne hij)).isUnit
  refine le_antisymm (le_iInf₂ fun l hl ↦ ?_) (adamsWeightSpace_le_eigenspace hk0 i)
  -- enlarge `b` so that `i < b`
  have hb' : ∀ x ∈ F (b + i + 1), IsOfFinAddOrder x := fun x hx ↦
    hb x (h.antitone (by omega) hx)
  exact eigenspace_le_eigenspace_of_commute_of_apply_sub_smul_mem (c := fun j ↦ (k : ℚ) ^ j)
    h.baseChange_zero (by omega : i < b + i + 1)
    (Submodule.baseChange_eq_bot_iff_isOfFinAddOrder.2 hb')
    (fun j _ ↦ h.baseChange_apply_sub_smul_mem hk0 j) (fun j _ hj ↦ hu hj.symm)
    (h.commute_baseChange hk0 hl) (h.baseChange_apply_sub_smul_mem hl i)

/-- If `Fᵇ` is torsion, there are no weights `i ≥ b`. -/
theorem adamsWeightSpace_eq_bot_of_le (hi : b ≤ i) : adamsWeightSpace ψ i = ⊥ := by
  have hle := (adamsWeightSpace_le_eigenspace (ψ := ψ) two_ne_zero i).trans <|
    (eigenspace_le_maxGenEigenspace (f := (ψ 2).toIntLinearMap.baseChange ℚ)).trans <|
      maxGenEigenspace_le_of_apply_sub_smul_mem_nat (n := b) (c := fun j ↦ ((2 : ℕ) : ℚ) ^ j)
        h.baseChange_zero
        (fun j _ ↦ h.baseChange_apply_sub_smul_mem two_ne_zero j)
        fun j hj ↦ (sub_ne_zero.2 ((injective_natCast_pow le_rfl).ne (by omega))).isUnit
  rwa [Submodule.baseChange_eq_bot_iff_isOfFinAddOrder.2 hb, le_bot_iff] at hle

/-- **The filtration is the filtration by weights.** If a step of an Adams filtration is torsion,
then the rationalization of `Fⁿ` is the sum of the subspaces of weight at least `n`. -/
theorem baseChange_eq_iSup_adamsWeightSpace (n : ℕ) :
    (AddSubgroup.toIntSubmodule (F n)).baseChange ℚ = ⨆ i ≥ n, adamsWeightSpace ψ i := by
  -- enlarge `b` so that `n ≤ b`
  have hb' : ∀ x ∈ F (b + n), IsOfFinAddOrder x := fun x hx ↦ hb x (h.antitone (by omega) hx)
  have key := eq_iSup_eigenspace_of_apply_sub_smul_mem (c := fun j ↦ ((2 : ℕ) : ℚ) ^ j)
    h.baseChange_zero (by omega : n ≤ b + n)
    (Submodule.baseChange_eq_bot_iff_isOfFinAddOrder.2 hb')
    (fun j _ ↦ h.baseChange_apply_sub_smul_mem two_ne_zero j)
    fun i _ j _ hij ↦ (sub_ne_zero.2 ((injective_natCast_pow le_rfl).ne hij)).isUnit
  simp only [h.eigenspace_eq_adamsWeightSpace hb le_rfl] at key
  refine key.trans (le_antisymm ?_ ?_)
  · exact iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_Ico.1 hi).1 le_rfl
  · refine iSup₂_le fun i hi ↦ ?_
    rcases lt_or_ge i (b + n) with hib | hib
    · exact le_iSup₂_of_le i (Finset.mem_Ico.2 ⟨hi, hib⟩) le_rfl
    · simp [h.adamsWeightSpace_eq_bot_of_le hb' hib]

/-- If a step of an Adams filtration is torsion, the weight subspaces span the rationalization. -/
theorem iSup_adamsWeightSpace : ⨆ i, adamsWeightSpace ψ i = ⊤ := by
  simpa [h.baseChange_zero] using (h.baseChange_eq_iSup_adamsWeightSpace hb 0).symm

/-- **The weight decomposition.** If a step of an Adams filtration is torsion, then `ℚ ⊗ A` is the
direct sum of its subspaces of weight `i`. -/
theorem isInternal_adamsWeightSpace : DirectSum.IsInternal (adamsWeightSpace ψ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_adamsWeightSpace ψ)
    (h.iSup_adamsWeightSpace hb)

/-- If `Fᵃ` is the whole group and some step is torsion, there are no weights `i < a`. -/
theorem adamsWeightSpace_eq_bot_of_lt {a : ℕ} (ha : F a = ⊤) (hi : i < a) :
    adamsWeightSpace ψ i = ⊥ := by
  have htop := h.baseChange_eq_iSup_adamsWeightSpace hb a
  rw [ha, map_top, Submodule.baseChange_top] at htop
  refine eq_bot_iff.2 (((iSupIndep_adamsWeightSpace ψ) i).le_bot.trans' (le_inf le_rfl ?_))
  refine le_top.trans (htop.le.trans (iSup₂_le fun j hj ↦ ?_))
  exact le_iSup₂_of_le j (by omega) le_rfl

/-- If `Fᵃ` is the whole group and `Fᵇ` is torsion, all weights `i` satisfy `a ≤ i < b`. This is the
condition on `s = Finset.Ico a b` under which the Lagrange projectors are the projections of the
weight decomposition. -/
theorem adamsWeightSpace_eq_bot_of_notMem_Ico {a : ℕ} (ha : F a = ⊤) (hi : i ∉ Finset.Ico a b) :
    adamsWeightSpace ψ i = ⊥ := by
  rcases lt_or_ge i a with hia | hia
  · exact h.adamsWeightSpace_eq_bot_of_lt hb ha hia
  · exact h.adamsWeightSpace_eq_bot_of_le hb (by simpa [hia] using hi)

end IsAdamsFiltration

end TauCeti
