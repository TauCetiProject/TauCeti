/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Pushout
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.Flat.Balanced.Basic

import TauCeti.Algebra.Category.Ring.Pushout
import TauCeti.RingTheory.Flat.Balanced.Pi
import TauCeti.RingTheory.Flat.Balanced.RightModule

/-!
# Coherence of amalgams of rings

Let `R = A *_C B` be a pushout of rings, not necessarily commutative, with `A` and `B` left coherent
and `C` left noetherian. If `R` is flat as a right module over `A`, `B` and `C`, then `R` is left
coherent (`TauCeti.isCoherentRing_of_isPushout`). In particular kernels of maps between finitely
presented left `R`-modules are finitely presented. The ring `R` itself is rarely noetherian: a
free product of two rings over a field usually is not.

This is a form of Åberg's theorem on the coherence of amalgamations. It applies to group algebras,
and to completed group algebras, of a group which is an amalgam of two subgroups over their
intersection, where `R` is free over the algebras of the three subgroups on coset representatives.

## Implementation notes

By Chase's theorem (`TauCeti.isCoherentRing_iff_forall_balancedFlat_pi`) it suffices that every
power `N = R^I` is flat as a right `R`-module. It is flat over `A` and over `B`. Flatness over `R`
is an extension property for characters: a balanced biadditive map `N × L → ℚ ⧸ ℤ`, for a submodule
`L` of a left `R`-module `M`, must extend to `N × M`. It extends to maps balanced over `A` and over
`B`. Their difference factors through `N × M ⧸ L` and is balanced over `C`, so by the
Mayer–Vietoris injection (`TauCeti.BalancedExtension.injective_changeBase_prod_of_isPushout`)
it is a sum of a map balanced over `A` and one balanced over `B`, and this corrects the two
extensions to a common one. That `C` is noetherian is used to pass from the injection for `R` to the
one for the power `R^I`.

## References

* H. Åberg, *Coherence of amalgamations*, J. Algebra 78 (1982), 372–385.
* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Doc. Math. 25 (2020), §4.
* S. U. Chase, *Direct products of modules*, Trans. Amer. Math. Soc. 97 (1960), 457–473.
-/

public section

open MulOpposite CategoryTheory

universe u

namespace TauCeti

local notation "ℚ⧸ℤ" => AddCircle (1 : ℚ)

/-- A biadditive map `φ` on `N × M`, for a right `R`-module `N` and a left `R`-module `M`, is
balanced over `A` with respect to a ring homomorphism `i : A →+* R`. -/
private def IsBalancedAlong {A R N M : Type*} [Ring A] [Ring R] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    [AddCommGroup M] [Module R M] (i : A →+* R) (φ : N →+ M →+ ℚ⧸ℤ) : Prop :=
  ∀ (a : A) (n : N) (m : M), φ (op (i a) • n) m = φ n (i a • m)

/-- A character of `N ⊗_A M` as a biadditive map on `N × M`. -/
private def curryTensor {A N M : Type*} [Ring A] [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup M]
    [Module A M] (χ : BalancedTensorProduct ℤ A N M →+ ℚ⧸ℤ) : N →+ M →+ ℚ⧸ℤ :=
  AddMonoidHom.mk' (fun n ↦ χ.comp (BalancedTensorProduct.mk ℤ A n).toAddMonoidHom)
    fun n n' ↦ AddMonoidHom.ext fun m ↦ by simp

private theorem curryTensor_apply {A N M : Type*} [Ring A] [AddCommGroup N] [Module Aᵐᵒᵖ N]
    [AddCommGroup M] [Module A M] (χ : BalancedTensorProduct ℤ A N M →+ ℚ⧸ℤ) (n : N) (m : M) :
    curryTensor χ n m = χ (BalancedTensorProduct.tmul ℤ A n m) :=
  congrArg χ (BalancedTensorProduct.mk_apply ℤ A n m)

section Glue

variable {A B C R N : Type u} [Ring A] [Ring B] [Ring C] [Ring R] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  {i : A →+* R} {j : B →+* R} {h : C →+* R}

/-- A map balanced over `A` and over `B` is balanced over the subring they generate. -/
private theorem IsBalancedAlong.id_of_closure {M : Type*} [AddCommGroup M] [Module R M]
    (hij : Subring.closure (Set.range i ∪ Set.range j) = ⊤) {φ : N →+ M →+ ℚ⧸ℤ}
    (hi : IsBalancedAlong i φ) (hj : IsBalancedAlong j φ) :
    IsBalancedAlong (RingHom.id R) φ := fun r n m ↦ by
  have hr : r ∈ Subring.closure (Set.range i ∪ Set.range j) := hij ▸ Subring.mem_top r
  rw [RingHom.id_apply]
  induction hr using Subring.closure_induction generalizing n m with
  | mem r hr =>
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := hr
    · exact hi a n m
    · exact hj b n m
  | zero => simp
  | one => simp
  | add r s _ _ hr hs => simp [add_smul, hr, hs]
  | neg r _ hr => simp [hr]
  | mul r s _ _ hr hs => rw [op_mul, mul_smul, hs, hr, mul_smul]

/-- If `N` is flat over `A`, then characters balanced over `A` extend from submodules. -/
private theorem exists_extension_of_balancedFlat [Module Aᵐᵒᵖ N]
    (hN : ∀ (a : A) (n : N), op a • n = op (i a) • n) [Module.BalancedFlat Aᵐᵒᵖ N]
    {M : Type u} [AddCommGroup M] [Module R M] (L : Submodule R M) {φ : N →+ L →+ ℚ⧸ℤ}
    (hφ : IsBalancedAlong i φ) :
    ∃ ψ : N →+ M →+ ℚ⧸ℤ, IsBalancedAlong i ψ ∧ ∀ n (l : L), ψ n l = φ n l := by
  let _ : Module A M := Module.compHom M i
  let _ : Module A L := Module.compHom L i
  let ι : L →ₗ[A] M := { L.subtype with map_smul' := fun _ _ ↦ rfl }
  have hι : Function.Injective (BalancedTensorProduct.lTensor ℤ N ι) :=
    Module.BalancedFlat.injective_lTensor L.injective_subtype
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_isDivisibleBy ℚ⧸ℤ).extension_property_addMonoidHom
    (BalancedTensorProduct.lTensor ℤ N ι).toAddMonoidHom hι
    (BalancedTensorProduct.liftAddHom φ fun a n l ↦ by rw [hN]; exact hφ a n l)
  refine ⟨curryTensor χ, fun a n m ↦ ?_, fun n l ↦ ?_⟩
  · rw [curryTensor_apply, curryTensor_apply, ← hN, BalancedTensorProduct.balance]
    rfl
  · have := DFunLike.congr_fun hχ (BalancedTensorProduct.tmul ℤ A n l)
    rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, BalancedTensorProduct.lTensor_tmul,
      BalancedTensorProduct.liftAddHom_tmul] at this
    exact (curryTensor_apply χ n (l : M)).trans this

/-- **Gluing characters over a pushout.** -/
private theorem exists_extension_of_glue
    (hij : Subring.closure (Set.range i ∪ Set.range j) = ⊤)
    {M : Type u} [AddCommGroup M] [Module R M] (L : Submodule R M)
    (hA : ∀ φ : N →+ L →+ ℚ⧸ℤ, IsBalancedAlong i φ →
      ∃ ψ : N →+ M →+ ℚ⧸ℤ, IsBalancedAlong i ψ ∧ ∀ n (l : L), ψ n l = φ n l)
    (hB : ∀ φ : N →+ L →+ ℚ⧸ℤ, IsBalancedAlong j φ →
      ∃ ψ : N →+ M →+ ℚ⧸ℤ, IsBalancedAlong j ψ ∧ ∀ n (l : L), ψ n l = φ n l)
    (hC : ∀ φ : N →+ (M ⧸ L) →+ ℚ⧸ℤ, IsBalancedAlong h φ →
      ∃ α β : N →+ (M ⧸ L) →+ ℚ⧸ℤ, IsBalancedAlong i α ∧ IsBalancedAlong j β ∧ φ = α + β)
    (hhi : ∀ c, ∃ a, h c = i a) (hhj : ∀ c, ∃ b, h c = j b)
    {φ : N →+ L →+ ℚ⧸ℤ} (hφ : IsBalancedAlong (RingHom.id R) φ) :
    ∃ ψ : N →+ M →+ ℚ⧸ℤ, IsBalancedAlong (RingHom.id R) ψ ∧ ∀ n (l : L), ψ n l = φ n l := by
  obtain ⟨ψA, hψA, hAφ⟩ := hA φ fun a ↦ hφ (i a)
  obtain ⟨ψB, hψB, hBφ⟩ := hB φ fun b ↦ hφ (j b)
  -- The difference of the two extensions descends to `N × M ⧸ L`.
  let δ : N →+ (M ⧸ L) →+ ℚ⧸ℤ := AddMonoidHom.mk'
    (fun n ↦ QuotientAddGroup.lift L.toAddSubgroup ((ψA - ψB) n) fun l hl ↦ by
      have h₁ := hAφ n ⟨l, hl⟩
      have h₂ := hBφ n ⟨l, hl⟩
      simp_all)
    fun n n' ↦ AddMonoidHom.ext fun y ↦ by
      obtain ⟨m, rfl⟩ := L.mkQ_surjective y
      exact DFunLike.congr_fun (map_add (ψA - ψB) n n') m
  have hδ (n : N) (m : M) : δ n (L.mkQ m) = ψA n m - ψB n m := rfl
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hC δ fun c n m ↦ by
    obtain ⟨m, rfl⟩ := L.mkQ_surjective m
    obtain ⟨a, ha⟩ := hhi c
    obtain ⟨b, hb⟩ := hhj c
    rw [← map_smul, hδ, hδ, ha, hψA, ← ha, hb, hψB]
  let π : (N →+ (M ⧸ L) →+ ℚ⧸ℤ) → N →+ M →+ ℚ⧸ℤ := fun γ ↦
    AddMonoidHom.mk' (fun n ↦ (γ n).comp L.mkQ.toAddMonoidHom) fun n n' ↦ by ext; simp
  have hπ (γ) (n : N) (m : M) : π γ n m = γ n (L.mkQ m) := rfl
  have hψ (n : N) (m : M) : (ψA - π α) n m = (ψB + π β) n m := by
    have := hδ n m
    rw [hαβ] at this
    simp only [add_apply, sub_apply, hπ] at this ⊢
    rw [eq_sub_iff_add_eq] at this
    rw [← this]
    abel
  refine ⟨ψA - π α, IsBalancedAlong.id_of_closure hij (fun a n m ↦ ?_) (fun b n m ↦ ?_), ?_⟩
  · simp only [sub_apply, hπ, hψA a n m, map_smul, hα a n]
  · rw [hψ, hψ]
    simp only [add_apply, hπ, hψB b n m, map_smul, hβ b n]
  · intro n l
    have : L.mkQ (l : M) = 0 := by simp
    rw [sub_apply, sub_apply, hπ, this, map_zero, sub_zero, hAφ]

/-- A right `R`-module `N` is flat if characters balanced over `R` extend from left ideals. -/
private theorem balancedFlat_of_exists_extension
    (H : ∀ (L : Ideal R) (φ : N →+ L →+ ℚ⧸ℤ), IsBalancedAlong (RingHom.id R) φ →
      ∃ ψ : N →+ R →+ ℚ⧸ℤ, IsBalancedAlong (RingHom.id R) ψ ∧ ∀ n (l : L), ψ n l = φ n l) :
    Module.BalancedFlat Rᵐᵒᵖ N := by
  refine Module.balancedFlat_mulOpposite_of_injective_lTensor fun L _ ↦
    (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  refine CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_
  obtain ⟨ψ, hψ, hψχ⟩ := H L (curryTensor χ) fun r n l ↦
    (curryTensor_apply χ _ _).trans <| (congrArg χ (BalancedTensorProduct.balance ℤ R r n l)).trans
      (curryTensor_apply χ _ _).symm
  -- `χ` factors through `N ⊗ L → N ⊗ R`, so it vanishes on the kernel.
  have hfac (w : BalancedTensorProduct ℤ R N L) :
      BalancedTensorProduct.liftAddHom ψ (fun r n l ↦ hψ r n l)
        (BalancedTensorProduct.lTensor ℤ N L.subtype w) = χ w := by
    induction w using BalancedTensorProduct.induction_on with
    | ht n l =>
      rw [BalancedTensorProduct.lTensor_tmul, BalancedTensorProduct.liftAddHom_tmul]
      exact (hψχ n l).trans (curryTensor_apply χ n l)
    | ha x y hx hy => rw [map_add, map_add, hx, hy]; exact (map_add χ x y).symm
  rw [← hfac, hz, map_zero]

end Glue

section Pushout

open BalancedExtension

/-- The biadditive map `(n, m) ↦ χ (k ↦ t (n k) m)` on `R^I × M` induced by a character `χ` of `T^I`
and a biadditive map `t : R × M → T`. -/
private def powerPairing {R M T I : Type*} [Ring R] [AddCommGroup M] [AddCommGroup T]
    (χ : (I → T) →+ ℚ⧸ℤ) (t : R →+ M →+ T) : (I → R) →+ M →+ ℚ⧸ℤ :=
  AddMonoidHom.mk'
    (fun n ↦ AddMonoidHom.mk' (fun m ↦ χ fun k ↦ t (n k) m) fun m m' ↦ by
      simp only [_root_.map_add, ← Pi.add_def])
    fun n n' ↦ AddMonoidHom.ext fun m ↦ by
      simp only [AddMonoidHom.mk'_apply, Pi.add_apply, _root_.map_add, add_apply, ← Pi.add_def]

private theorem powerPairing_apply {R M T I : Type*} [Ring R] [AddCommGroup M] [AddCommGroup T]
    (χ : (I → T) →+ ℚ⧸ℤ) (t : R →+ M →+ T) (n : I → R) (m : M) :
    powerPairing χ t n m = χ fun k ↦ t (n k) m := (rfl)

/-- `powerPairing χ t` is balanced over `A` if `t` is. -/
private theorem isBalancedAlong_powerPairing {A R M T I : Type*} [Ring A] [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup T] {i : A →+* R} (χ : (I → T) →+ ℚ⧸ℤ)
    {t : R →+ M →+ T} (ht : ∀ r a m, t (r * i a) m = t r (i a • m)) :
    IsBalancedAlong i (powerPairing χ t) := fun a n m ↦ by
  simp only [powerPairing_apply, Pi.smul_apply, op_smul_eq_mul, ht]

variable {A B C R : Type u} [Ring A] [Ring B] [Ring C] [Ring R] {f : C →+* A} {g : C →+* B}
  {i : A →+* R} {j : B →+* R} {h : C →+* R}

/-- Over a left noetherian ring `C` over which `R` is right flat, `R^I ⊗_C M` embeds into the
product over `I` of the modules `(R ⊗_A M) × (R ⊗_B M)`. -/
private theorem exists_injective_of_isPushout [IsNoetherianRing C]
    (sq : IsPushout (RingCat.ofHom f) (RingCat.ofHom g) (RingCat.ofHom i) (RingCat.ofHom j))
    (hf : i.comp f = h) (hg : j.comp g = h) [Module.BalancedFlat Cᵐᵒᵖ (Scalars h)] (I : Type u)
    {M : Type u} [AddCommGroup M] [Module R M] [Module A M] [Module B M] [Module C M]
    (hA : ∀ (a : A) (m : M), a • m = i a • m) (hB : ∀ (b : B) (m : M), b • m = j b • m)
    (hCA : ∀ (c : C) (m : M), c • m = f c • m) (hCB : ∀ (c : C) (m : M), c • m = g c • m) :
    ∃ J : BalancedTensorProduct ℤ C (I → Scalars h) M →+
        (I → BalancedExtension i M × BalancedExtension j M), Function.Injective J ∧
      ∀ (n : I → R) (m : M), J (BalancedTensorProduct.tmul ℤ C (fun k ↦ Scalars.of h (n k)) m) =
        fun k ↦ (tmul i (n k) m, tmul j (n k) m) := by
  let κ := (changeBase (M := M) hf hCA).prod (changeBase hg hCB)
  have hκ : Function.Injective κ :=
    injective_changeBase_prod_of_isPushout sq hf hg hA hB hCA hCB
  let J : BalancedTensorProduct ℤ C (I → Scalars h) M →+
      (I → BalancedExtension i M × BalancedExtension j M) :=
    AddMonoidHom.pi fun k ↦ κ.toAddMonoidHom.comp (BalancedTensorProduct.rTensor ℤ M
      (LinearMap.proj (R := Cᵐᵒᵖ) (φ := fun _ : I ↦ Scalars h) k)).toAddMonoidHom
  have hJ (z) (k : I) : J z k = κ (BalancedTensorProduct.rTensor ℤ M
      (LinearMap.proj (R := Cᵐᵒᵖ) (φ := fun _ : I ↦ Scalars h) k) z) := rfl
  refine ⟨J, (injective_iff_map_eq_zero _).mpr fun z hz ↦
    BalancedTensorProduct.eq_zero_of_forall_rTensor_proj_eq_zero fun k ↦ hκ ?_, fun n m ↦
      funext fun k ↦ ?_⟩
  · rw [← hJ, hz, Pi.zero_apply, _root_.map_zero]
  · rw [hJ, BalancedTensorProduct.rTensor_tmul, LinearMap.proj_apply, ← tmul_def,
      LinearMap.prod_apply, Function.prod_apply, changeBase_tmul, changeBase_tmul]

/-- Let `R` be the pushout of `A` and `B` over a left noetherian ring `C`, flat as a right
`C`-module. Then every character of `R^I × M` balanced over `C` is a sum of one balanced over `A`
and one balanced over `B`. -/
private theorem exists_eq_add_of_isPushout [IsNoetherianRing C]
    (sq : IsPushout (RingCat.ofHom f) (RingCat.ofHom g) (RingCat.ofHom i) (RingCat.ofHom j))
    (hf : i.comp f = h) (hg : j.comp g = h) [Module.BalancedFlat Cᵐᵒᵖ (Scalars h)] {I M : Type u}
    [AddCommGroup M] [Module R M] {φ : (I → R) →+ M →+ ℚ⧸ℤ} (hφ : IsBalancedAlong h φ) :
    ∃ α β : (I → R) →+ M →+ ℚ⧸ℤ, IsBalancedAlong i α ∧ IsBalancedAlong j β ∧ φ = α + β := by
  let _ : Module A M := Module.compHom M i
  let _ : Module B M := Module.compHom M j
  let _ : Module C M := Module.compHom M h
  obtain ⟨J, hJ, hJ_tmul⟩ := exists_injective_of_isPushout (M := M) sq hf hg I
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun c m ↦ congrArg (· • m) (RingHom.congr_fun hf c).symm)
    fun c m ↦ congrArg (· • m) (RingHom.congr_fun hg c).symm
  -- Extend the character of `R^I ⊗_C M` given by `φ`, and take the two components.
  let φ' : (I → Scalars h) →+ M →+ ℚ⧸ℤ :=
    φ.comp (AddMonoidHom.piMap fun _ ↦ (Scalars.of h).symm.toAddMonoidHom)
  have hφ' (n : I → R) : φ' (fun k ↦ Scalars.of h (n k)) = φ n :=
    congrArg φ (funext fun k ↦ (Scalars.of h).symm_apply_apply (n k))
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_isDivisibleBy ℚ⧸ℤ).extension_property_addMonoidHom J hJ
    (BalancedTensorProduct.liftAddHom φ' fun c n m ↦ by
      obtain ⟨n, rfl⟩ : ∃ n' : I → R, (fun k ↦ Scalars.of h (n' k)) = n :=
        ⟨fun k ↦ (Scalars.of h).symm (n k), funext fun k ↦ (Scalars.of h).apply_symm_apply _⟩
      have : op c • (fun k ↦ Scalars.of h (n k)) = fun k ↦ Scalars.of h ((op (h c) • n) k) :=
        funext fun k ↦ Scalars.op_smul_of h c (n k)
      rw [this, hφ', hφ']
      exact hφ c n m)
  let tA : R →+ M →+ BalancedExtension i M × BalancedExtension j M := AddMonoidHom.mk'
    (fun r ↦ AddMonoidHom.mk' (fun m ↦ (tmul i r m, 0)) fun m m' ↦ by simp [tmul_add])
    fun r s ↦ AddMonoidHom.ext fun m ↦ by simp [add_tmul]
  let tB : R →+ M →+ BalancedExtension i M × BalancedExtension j M := AddMonoidHom.mk'
    (fun r ↦ AddMonoidHom.mk' (fun m ↦ (0, tmul j r m)) fun m m' ↦ by simp [tmul_add])
    fun r s ↦ AddMonoidHom.ext fun m ↦ by simp [add_tmul]
  refine ⟨powerPairing χ tA, powerPairing χ tB,
    isBalancedAlong_powerPairing χ fun r a m ↦ Prod.ext (tmul_smul r a m).symm rfl,
    isBalancedAlong_powerPairing χ fun r b m ↦ Prod.ext rfl (tmul_smul r b m).symm,
    AddMonoidHom.ext fun n ↦ AddMonoidHom.ext fun m ↦ ?_⟩
  have h₁ := DFunLike.congr_fun hχ
    (BalancedTensorProduct.tmul ℤ C (fun k ↦ Scalars.of h (n k)) m)
  rw [AddMonoidHom.comp_apply, BalancedTensorProduct.liftAddHom_tmul, hφ', hJ_tmul] at h₁
  rw [← h₁, add_apply, add_apply, powerPairing_apply, powerPairing_apply, ← _root_.map_add]
  exact congrArg χ (funext fun k ↦ by simp [tA, tB])

/-- Powers of an amalgam are flat. Let `R` be the pushout of the left coherent rings `A` and `B`
over a left noetherian ring `C`. If `R` is flat as a right module over `A`, `B` and `C`, then every
power `R^I` is flat as a right `R`-module. -/
private theorem balancedFlat_pi_of_isPushout [IsCoherentRing A] [IsCoherentRing B]
    [IsNoetherianRing C]
    (sq : IsPushout (RingCat.ofHom f) (RingCat.ofHom g) (RingCat.ofHom i) (RingCat.ofHom j))
    [Module.BalancedFlat Aᵐᵒᵖ (Scalars i)] [Module.BalancedFlat Bᵐᵒᵖ (Scalars j)]
    [Module.BalancedFlat Cᵐᵒᵖ (Scalars (i.comp f))] (I : Type u) :
    Module.BalancedFlat Rᵐᵒᵖ (I → R) := by
  have hg : j.comp g = i.comp f := (congrArg RingCat.Hom.hom sq.w).symm
  -- `R^I` with its right actions of `A` and `B` is the power of `Scalars i` and `Scalars j`.
  let _ : Module Aᵐᵒᵖ (I → R) := inferInstanceAs (Module Aᵐᵒᵖ (I → Scalars i))
  let _ : Module Bᵐᵒᵖ (I → R) := inferInstanceAs (Module Bᵐᵒᵖ (I → Scalars j))
  have : Module.BalancedFlat Aᵐᵒᵖ (I → R) :=
    Module.BalancedFlat.pi_of_isCoherentRing (M := fun _ : I ↦ Scalars i)
  have : Module.BalancedFlat Bᵐᵒᵖ (I → R) :=
    Module.BalancedFlat.pi_of_isCoherentRing (M := fun _ : I ↦ Scalars j)
  refine balancedFlat_of_exists_extension fun L φ hφ ↦
    exists_extension_of_glue (h := i.comp f)
      (RingCat.closure_range_union_range_eq_top_of_isPushout sq) L
      (fun ψ hψ ↦ exists_extension_of_balancedFlat (fun _ _ ↦ rfl) L hψ)
      (fun ψ hψ ↦ exists_extension_of_balancedFlat (fun _ _ ↦ rfl) L hψ)
      (fun ψ hψ ↦ exists_eq_add_of_isPushout sq rfl hg hψ) (fun c ↦ ⟨f c, rfl⟩)
      (fun c ↦ ⟨g c, (RingHom.congr_fun hg c).symm⟩) hφ

/-- **Coherence of amalgams** (Åberg). Let `R` be the pushout, in the category of rings, of the left
coherent rings `A` and `B` over a left noetherian ring `C`. If `R` is flat as a right module over
`A`, `B` and `C`, then `R` is left coherent. -/
theorem isCoherentRing_of_isPushout [IsCoherentRing A] [IsCoherentRing B] [IsNoetherianRing C]
    (sq : IsPushout (RingCat.ofHom f) (RingCat.ofHom g) (RingCat.ofHom i) (RingCat.ofHom j))
    [Module.BalancedFlat Aᵐᵒᵖ (Scalars i)] [Module.BalancedFlat Bᵐᵒᵖ (Scalars j)]
    [Module.BalancedFlat Cᵐᵒᵖ (Scalars (i.comp f))] : IsCoherentRing R :=
  isCoherentRing_iff_forall_balancedFlat_pi.mpr (balancedFlat_pi_of_isPushout sq)

end Pushout

end TauCeti
