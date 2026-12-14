/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.EtaleTransfer
public import TauCeti.RingTheory.Grassmannian.Isotropic
public import TauCeti.RingTheory.Grassmannian.StableLocus

/-!
# Stable isotropic submodules of a scalar extension

Let `M` be a module over a commutative `R`-algebra `E`, with an `E`-valued pairing `B`.
On the Grassmannian of `M` over `R`, impose stability under multiplication by every
element of `E` and isotropy for the trace transfer of `B`.

After extension to an `R`-algebra `A`, stability is exactly the condition of coming from
an `A ⊗[R] E`-submodule. If `E` is étale over a field, vanishing of the combined ideal
is equivalent to coming from a submodule isotropic for the extended `E`-valued form.
The point of the Grassmannian specifies the rank of the quotient over `A`.
-/

public section

universe u v w

open TensorProduct TauCeti.CentralBaseChange

attribute [local instance low] TauCeti.CentralBaseChange.module

namespace TauCeti.CentralBaseChange

variable {R : Type*} [CommSemiring R] {A : Type*} [CommSemiring A] [Algebra R A]
  {E : Type*} [Semiring E] [Algebra R E]
  {M : Type*} [AddCommMonoid M] [Module R M] [Module E M] [IsScalarTower R E M]

variable (E) in
/-- An `A`-submodule comes from an `A ⊗[R] E`-submodule iff it is stable under every
endomorphism obtained by extending multiplication by an element of `E`. -/
theorem exists_restrictScalars_eq_iff (N : Submodule A (A ⊗[R] M)) :
    (∃ W : Submodule (A ⊗[R] E) (A ⊗[R] M), W.restrictScalars A = N) ↔
      ∀ e : E, N ∈ Module.End.invtSubmodule ((Algebra.lsmul R R M e).baseChange A) := by
  simp only [Module.End.mem_invtSubmodule]
  constructor
  · rintro ⟨W, rfl⟩ e x hx
    change (Algebra.lsmul R R M e).baseChange A x ∈ W
    simpa [smul_def, lsmul_tmul] using W.smul_mem ((1 : A) ⊗ₜ[R] e) (show x ∈ W from hx)
  · intro h
    refine ⟨{ N.toAddSubmonoid with smul_mem' := ?_ }, rfl⟩
    intro t x hx
    induction t using TensorProduct.inductionOn with
    | add t u ht hu =>
      rw [add_smul]
      exact N.add_mem ht hu
    | tmul a e =>
      rw [smul_def, lsmul_tmul]
      exact N.smul_mem a (h e hx)

end TauCeti.CentralBaseChange

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {E : Type*} [CommRing E] [Algebra R E]
  {M : Type v} [AddCommGroup M] [Module R M] [Module E M] [IsScalarTower R E M]
  {k : ℕ} {A S : Type w} [CommRing A] [Algebra R A] [CommRing S] [Algebra R S]

/-- The sum of the trace-isotropy ideal and the stability ideals for all multiplications by
elements of `E`. -/
noncomputable def stableIsotropicLocus (N : G(k, A ⊗[R] M; A)) (B : LinearMap.BilinForm E M) :
    Ideal A :=
  N.isotropicLocus ((Algebra.trace R E).compBilinForm B) ⊔
    ⨆ e : E, N.stableLocus (Algebra.lsmul R R M e)

/-- The trace-isotropy equations are among the equations for stable isotropic submodules. -/
theorem isotropicLocus_le_stableIsotropicLocus (N : G(k, A ⊗[R] M; A))
    (B : LinearMap.BilinForm E M) :
    N.isotropicLocus ((Algebra.trace R E).compBilinForm B) ≤ N.stableIsotropicLocus B :=
  le_sup_left

/-- The combined ideal commutes with arbitrary scalar extension of the test algebra. -/
@[simp]
theorem stableIsotropicLocus_map (f : A →ₐ[R] S) (N : G(k, A ⊗[R] M; A))
    (B : LinearMap.BilinForm E M) :
    (map f N).stableIsotropicLocus B = Ideal.map f (N.stableIsotropicLocus B) := by
  simp [stableIsotropicLocus, Ideal.map_sup, Ideal.map_iSup]

/-- It suffices to impose the stability equations for an `R`-spanning family of `E`.
In particular, a finite algebra needs only a finite family of endomorphisms. -/
theorem stableIsotropicLocus_eq_of_span_eq_top (N : G(k, A ⊗[R] M; A))
    (B : LinearMap.BilinForm E M) {ι : Type*} (e : ι → E)
    (he : Submodule.span R (Set.range e) = ⊤) :
    N.stableIsotropicLocus B = N.isotropicLocus ((Algebra.trace R E).compBilinForm B) ⊔
      ⨆ i, N.stableLocus (Algebra.lsmul R R M (e i)) := by
  unfold stableIsotropicLocus
  congr 1
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun i ↦
    le_iSup (fun s : E ↦ N.stableLocus (Algebra.lsmul R R M s)) (e i))
  have ht : t ∈ Submodule.span R (Set.range e) := he.symm ▸ Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i, rfl⟩ := ht
    exact le_iSup (fun j ↦ N.stableLocus (Algebra.lsmul R R M (e j))) i
  | zero => simp
  | add s t _ _ hs ht =>
    rw [stableLocus_le_iff] at hs ht ⊢
    intro φ x hx
    simpa only [map_add, LinearMap.baseChange_add, LinearMap.add_apply] using
      add_mem (hs φ x hx) (ht φ x hx)
  | smul a t _ ht =>
    rw [stableLocus_le_iff] at ht ⊢
    intro φ x hx
    rw [map_smul, LinearMap.baseChange_smul, LinearMap.smul_apply,
      ← algebraMap_smul A a, map_smul, map_smul]
    exact Submodule.smul_mem _ _ (ht φ x hx)

/-- For the base algebra itself, stability is automatic and the trace pairing is unchanged. -/
@[simp]
theorem stableIsotropicLocus_self (N : G(k, A ⊗[R] M; A)) (B : LinearMap.BilinForm R M) :
    N.stableIsotropicLocus B = N.isotropicLocus B := by
  have h (r : R) : N.stableLocus (Algebra.lsmul R R M r) = ⊥ := by
    rw [stableLocus_eq_bot_iff, Module.End.mem_invtSubmodule,
      show Algebra.lsmul R R M r = r • (LinearMap.id : M →ₗ[R] M) from rfl,
      LinearMap.baseChange_smul, LinearMap.baseChange_id]
    intro x hx
    exact N.toSubmodule.smul_of_tower_mem r hx
  simp only [stableIsotropicLocus, Algebra.trace_self, LinearMap.id_compBilinForm, h,
    iSup_bot, sup_bot_eq]

/-- Vanishing of the combined ideal means the point underlies a submodule over the extended
algebra which is isotropic for the trace pairing. -/
theorem stableIsotropicLocus_eq_bot_iff_trace (N : G(k, A ⊗[R] M; A))
    (B : LinearMap.BilinForm E M) :
    N.stableIsotropicLocus B = ⊥ ↔
      (∃ W : Submodule (A ⊗[R] E) (A ⊗[R] M), W.restrictScalars A = N.toSubmodule) ∧
        N.toSubmodule ≤ (((Algebra.trace R E).compBilinForm B).baseChange A).orthogonal
          N.toSubmodule := by
  simp only [stableIsotropicLocus, sup_eq_bot_iff, iSup_eq_bot, stableLocus_eq_bot_iff,
    isotropicLocus_eq_bot_iff, exists_restrictScalars_eq_iff]
  exact and_comm

/-- For an étale algebra over a field, vanishing of the combined ideal detects exactly
the submodules isotropic for the extended algebra-valued form. -/
theorem stableIsotropicLocus_eq_bot_iff {K : Type u} [Field K] [Algebra K E]
    [Algebra.Etale K E] [Module K M] [IsScalarTower K E M] [Algebra K A]
    (N : G(k, A ⊗[K] M; A)) (B : LinearMap.BilinForm E M) :
    N.stableIsotropicLocus B = ⊥ ↔
      ∃ W : Submodule (A ⊗[K] E) (A ⊗[K] M), W.restrictScalars A = N.toSubmodule ∧
        W ≤ (B.centralBaseChange K A).orthogonal W := by
  rw [stableIsotropicLocus_eq_bot_iff_trace]
  constructor
  · rintro ⟨⟨W, hW⟩, h⟩
    refine ⟨W, hW, ?_⟩
    rwa [← hW, LinearMap.BilinForm.orthogonal_baseChange_trace_compBilinForm,
      Submodule.restrictScalars_le] at h
  · rintro ⟨W, hW, h⟩
    refine ⟨⟨W, hW⟩, ?_⟩
    rwa [← hW, LinearMap.BilinForm.orthogonal_baseChange_trace_compBilinForm,
      Submodule.restrictScalars_le]

end Module.Grassmannian
