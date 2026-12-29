/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Contraction
public import TauCeti.RingTheory.Connection.DeRham
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.Connection.Higgs.Contraction

/-!
# Testing Griffiths transversality on generators

For a descending filtration and projective differentials, transversality can be checked
on generators of the filtration steps along a spanning family of directions.
-/

public section

namespace TauCeti.ModuleConnection

/-- It suffices to check that the directional operators lower the filtration on
generators. Descent of the filtration absorbs the Leibniz term. -/
theorem isGriffithsTransversal_iff_contract_on {R A Ω M : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup Ω] [Module A Ω] [Module R Ω]
    [Module.Projective A Ω] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M)
    {F : ℤ → Submodule A M} (hF : Antitone F)
    {s : Set (Module.Dual A Ω)} (hs : Submodule.span A s = ⊤)
    {t : ℤ → Set M} (ht : ∀ i, Submodule.span A (t i) = F i) :
    c.IsGriffithsTransversal F ↔ ∀ i, ∀ m ∈ t i, ∀ φ ∈ s, c.contract φ m ∈ F (i - 1) := by
  constructor
  · intro h i m hm φ _
    exact h.contract_mem φ (sub_add_cancel i 1) (ht i ▸ Submodule.subset_span hm)
  · rw [isGriffithsTransversal_iff]
    intro h i m hm
    rw [LinearMap.rTensor_def, Submodule.tensor_mem_range_iff_forall_tensorComponent_mem]
    intro φ
    have hφ : φ ∈ Submodule.span A s := by rw [hs]; exact Submodule.mem_top
    refine (Submodule.image_span_subset (LinearMap.tensorComponent.flip (c m)) s
      (F (i - 1))).2 ?_ ⟨φ, hφ, LinearMap.flip_apply LinearMap.tensorComponent φ (c m)⟩
    intro ψ hψ
    rw [LinearMap.flip_apply, ← contract_apply]
    rw [← ht i] at hm
    induction hm using Submodule.span_induction with
    | zero => simp
    | mem x hx => exact h i x hx ψ hψ
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x hx ih =>
      rw [contract_leibniz]
      exact add_mem ((F _).smul_mem _ ih)
        ((F _).smul_mem _ (hF (by omega : i - 1 ≤ i) ((ht i) ▸ hx)))

end TauCeti.ModuleConnection
