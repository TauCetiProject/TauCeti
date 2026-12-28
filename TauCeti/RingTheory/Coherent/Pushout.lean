/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Pushout
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.Flat.Balanced.Basic

import TauCeti.Algebra.Category.Ring.Pushout.Generation
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Pairing
import TauCeti.RingTheory.Flat.Balanced.Pi
import TauCeti.RingTheory.Flat.Balanced.RightModule

/-!
# Coherence of amalgams of rings

Let `R = A *_C B` be a pushout of rings, not necessarily commutative, with `A` and `B` left coherent
and `C` left noetherian. If `R` is flat as a right module over `A`, `B` and `C`, then `R` is left
coherent (`CategoryTheory.IsPushout.isCoherentRing`). In particular kernels of maps between finitely
presented left `R`-modules are finitely presented. The ring `R` itself is rarely noetherian: a
free product of two rings over a field usually is not.

This is a form of Åberg's theorem on the coherence of amalgamations. It applies to the group algebra
of an amalgam of two subgroups over their intersection if the group algebras of the two subgroups
are left coherent and that of the intersection is left noetherian. There `R` is free over the
algebras of the three subgroups on coset representatives. The identification of the group algebra
with the pushout is not carried out here. The intended application is to the
augmented Iwasawa algebra of an amalgam of compact open subgroups of a locally profinite group,
where `A`, `B` and `C` are the completed group algebras of the three subgroups.

## Implementation notes

By Chase's theorem (`TauCeti.isCoherentRing_iff_forall_balancedFlat_pi`) it suffices that every
power `N = R^I` is flat as a right `R`-module. It is flat over `A` and over `B`. Flatness over `R`
is an extension property for characters: a balanced biadditive map `N × L → ℚ ⧸ ℤ`, for a submodule
`L` of a left `R`-module `M`, must extend to `N × M`. It extends to maps balanced over `A` and over
`B`. Their difference factors through `N × M ⧸ L` and is balanced over `C`, so by the
Mayer–Vietoris injection (`CategoryTheory.IsPushout.injective_mapOfComp_prod`) it is a sum of a map
balanced over `A` and one balanced over `B`, and this corrects the two extensions to a common one.
That `C` is noetherian is used to pass from the injection for `R` to the one for the power `R^I`.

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

section Glue

variable {A B C R N : Type u} [Ring A] [Ring B] [Ring C] [Ring R] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  {i : A →+* R} {j : B →+* R} {h : C →+* R}

/-- **Gluing characters over a pushout.** -/
private theorem exists_extension_of_glue
    (hij : Subring.closure (Set.range i ∪ Set.range j) = ⊤)
    {M : Type u} [AddCommGroup M] [Module R M] (L : Submodule R M)
    (hA : ∀ φ : N →+ L →+ ℚ⧸ℤ, φ.IsBalancedAlong i →
      ∃ ψ : N →+ M →+ ℚ⧸ℤ, ψ.IsBalancedAlong i ∧ ∀ n (l : L), ψ n l = φ n l)
    (hB : ∀ φ : N →+ L →+ ℚ⧸ℤ, φ.IsBalancedAlong j →
      ∃ ψ : N →+ M →+ ℚ⧸ℤ, ψ.IsBalancedAlong j ∧ ∀ n (l : L), ψ n l = φ n l)
    (hC : ∀ φ : N →+ (M ⧸ L) →+ ℚ⧸ℤ, φ.IsBalancedAlong h →
      ∃ α β : N →+ (M ⧸ L) →+ ℚ⧸ℤ, α.IsBalancedAlong i ∧ β.IsBalancedAlong j ∧ φ = α + β)
    (hhi : ∀ c, ∃ a, h c = i a) (hhj : ∀ c, ∃ b, h c = j b)
    {φ : N →+ L →+ ℚ⧸ℤ} (hφ : φ.IsBalancedAlong (RingHom.id R)) :
    ∃ ψ : N →+ M →+ ℚ⧸ℤ, ψ.IsBalancedAlong (RingHom.id R) ∧ ∀ n (l : L), ψ n l = φ n l := by
  obtain ⟨ψA, hψA, hAφ⟩ := hA φ <| AddMonoidHom.isBalancedAlong_iff.mpr fun a ↦ hφ.map_op_smul (i a)
  obtain ⟨ψB, hψB, hBφ⟩ := hB φ <| AddMonoidHom.isBalancedAlong_iff.mpr fun b ↦ hφ.map_op_smul (j b)
  -- The difference of the two extensions descends to `N × M ⧸ L`. It is only additive in `M`, so it
  -- is lifted along `M → M ⧸ L` as a map of additive groups. By definition `M ⧸ L` is the quotient
  -- by the additive subgroup of `L`, so `map_add'` and `hδ` hold by the values of the lift.
  let δ : N →+ (M ⧸ L) →+ ℚ⧸ℤ := AddMonoidHom.mk'
    (fun n ↦ QuotientAddGroup.lift L.toAddSubgroup ((ψA - ψB) n) fun l hl ↦ by
      have h₁ : ψA n l = φ n ⟨l, hl⟩ := hAφ n ⟨l, hl⟩
      have h₂ : ψB n l = φ n ⟨l, hl⟩ := hBφ n ⟨l, hl⟩
      rw [sub_apply, AddMonoidHom.mem_ker, sub_apply, h₁, h₂, sub_self])
    fun n n' ↦ AddMonoidHom.ext fun y ↦ by
      obtain ⟨m, rfl⟩ := L.mkQ_surjective y
      exact DFunLike.congr_fun (map_add (ψA - ψB) n n') m
  have hδ (n : N) (m : M) : δ n (L.mkQ m) = ψA n m - ψB n m := rfl
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hC δ <| AddMonoidHom.isBalancedAlong_iff.mpr fun c n m ↦ by
    obtain ⟨m, rfl⟩ := L.mkQ_surjective m
    obtain ⟨a, ha⟩ := hhi c
    obtain ⟨b, hb⟩ := hhj c
    rw [← map_smul, hδ, hδ, ha, hψA.map_op_smul, ← ha, hb, hψB.map_op_smul]
  let π (γ : N →+ (M ⧸ L) →+ ℚ⧸ℤ) : N →+ M →+ ℚ⧸ℤ := γ.compl₂ L.mkQ.toAddMonoidHom
  have hπ (γ) (n : N) (m : M) : π γ n m = γ n (L.mkQ m) := rfl
  have hψ (n : N) (m : M) : (ψA - π α) n m = (ψB + π β) n m := by
    have := hδ n m
    rw [hαβ] at this
    simp only [add_apply, sub_apply, hπ] at this ⊢
    rw [eq_sub_iff_add_eq] at this
    rw [← this]
    abel
  refine ⟨ψA - π α, AddMonoidHom.IsBalancedAlong.id_of_closure hij
    (AddMonoidHom.isBalancedAlong_iff.mpr fun a n m ↦ ?_)
    (AddMonoidHom.isBalancedAlong_iff.mpr fun b n m ↦ ?_), ?_⟩
  · simp only [sub_apply, hπ, hψA.map_op_smul, map_smul, hα.map_op_smul]
  · rw [hψ, hψ]
    simp only [add_apply, hπ, hψB.map_op_smul, map_smul, hβ.map_op_smul]
  · intro n l
    have : L.mkQ (l : M) = 0 := by simp
    rw [sub_apply, sub_apply, hπ, this, map_zero, sub_zero, hAφ]

end Glue

section Pushout

open BalancedExtension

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
  let κ := (mapOfComp (M := M) hf hCA).prod (mapOfComp hg hCB)
  have hκ : Function.Injective κ :=
    sq.injective_mapOfComp_prod hf hg hA hB hCA hCB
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
  · simp [hJ, κ, ← tmul_def]

/-- Let `R` be the pushout of `A` and `B` over a left noetherian ring `C`, flat as a right
`C`-module. Then every character of `R^I × M` balanced over `C` is a sum of one balanced over `A`
and one balanced over `B`. -/
private theorem exists_eq_add_of_isPushout [IsNoetherianRing C]
    (sq : IsPushout (RingCat.ofHom f) (RingCat.ofHom g) (RingCat.ofHom i) (RingCat.ofHom j))
    (hf : i.comp f = h) (hg : j.comp g = h) [Module.BalancedFlat Cᵐᵒᵖ (Scalars h)] {I M : Type u}
    [AddCommGroup M] [Module R M] {φ : (I → R) →+ M →+ ℚ⧸ℤ} (hφ : φ.IsBalancedAlong h) :
    ∃ α β : (I → R) →+ M →+ ℚ⧸ℤ, α.IsBalancedAlong i ∧ β.IsBalancedAlong j ∧ φ = α + β := by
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
      exact hφ.map_op_smul c n m)
  let tA : R →+ M →+ BalancedExtension i M × BalancedExtension j M :=
    (tmulHom i M).compr₂ (AddMonoidHom.inl _ _)
  let tB : R →+ M →+ BalancedExtension i M × BalancedExtension j M :=
    (tmulHom j M).compr₂ (AddMonoidHom.inr _ _)
  have htA : tA.IsBalancedAlong i := AddMonoidHom.isBalancedAlong_iff.mpr fun a r m ↦ by
    simp only [tA, AddMonoidHom.compr₂_apply, tmulHom_apply, op_smul_eq_mul]
    exact congrArg _ (tmul_smul r a m).symm
  have htB : tB.IsBalancedAlong j := AddMonoidHom.isBalancedAlong_iff.mpr fun b r m ↦ by
    simp only [tB, AddMonoidHom.compr₂_apply, tmulHom_apply, op_smul_eq_mul]
    exact congrArg _ (tmul_smul r b m).symm
  refine ⟨χ.piCompPairing tA, χ.piCompPairing tB, htA.piCompPairing χ, htB.piCompPairing χ,
    AddMonoidHom.ext fun n ↦ AddMonoidHom.ext fun m ↦ ?_⟩
  have h₁ := DFunLike.congr_fun hχ
    (BalancedTensorProduct.tmul ℤ C (fun k ↦ Scalars.of h (n k)) m)
  rw [AddMonoidHom.comp_apply, BalancedTensorProduct.liftAddHom_tmul, hφ', hJ_tmul] at h₁
  simp only [← h₁, add_apply, AddMonoidHom.piCompPairing_apply, ← _root_.map_add]
  exact congrArg χ (funext fun k ↦ by simp [tA, tB])

/-- Over a left coherent ring `A`, if `R` is flat as a right `A`-module through `i : A →+* R`, then
so is every power `R^I`, for the right action of `A` restricted along `i`. -/
private theorem balancedFlat_pi_of_scalars [IsCoherentRing A] [Module.BalancedFlat Aᵐᵒᵖ (Scalars i)]
    (I : Type u) [Module Aᵐᵒᵖ (I → R)]
    (hN : ∀ (a : A) (n : I → R), op a • n = op (i a) • n) : Module.BalancedFlat Aᵐᵒᵖ (I → R) :=
  have := Module.BalancedFlat.pi_of_isCoherentRing (A := A) (M := fun _ : I ↦ Scalars i)
  .of_linearEquiv (M := I → Scalars i)
    { AddEquiv.piCongrRight fun _ : I ↦ Scalars.of i with
      map_smul' := fun a n ↦ funext fun k ↦ by
        induction a using MulOpposite.rec' with
        | _ a => simp [hN, Scalars.op_smul_of] }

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
  -- `A` and `B` act on `R^I` on the right through `i` and `j`.
  let _ : Module Aᵐᵒᵖ (I → R) := Module.compHom _ (RingHom.op i)
  let _ : Module Bᵐᵒᵖ (I → R) := Module.compHom _ (RingHom.op j)
  have hA (a : A) (n : I → R) : op a • n = op (i a) • n := rfl
  have hB (b : B) (n : I → R) : op b • n = op (j b) • n := rfl
  have := balancedFlat_pi_of_scalars I hA
  have := balancedFlat_pi_of_scalars I hB
  exact Module.balancedFlat_mulOpposite_of_exists_extension fun L _ φ hφ ↦
    exists_extension_of_glue (h := i.comp f) sq.closure_range_union_range_eq_top L
      (fun ψ hψ ↦ Module.BalancedFlat.exists_isBalancedAlong_extension hA L hψ)
      (fun ψ hψ ↦ Module.BalancedFlat.exists_isBalancedAlong_extension hB L hψ)
      (fun ψ hψ ↦ exists_eq_add_of_isPushout sq rfl hg hψ) (fun c ↦ ⟨f c, rfl⟩)
      (fun c ↦ ⟨g c, (RingHom.congr_fun hg c).symm⟩) hφ

/-- **Coherence of amalgams** (Åberg). Let `R` be the pushout, in the category of rings, of the left
coherent rings `A` and `B` over a left noetherian ring `C`. If `R` is flat as a right module over
`A`, `B` and `C`, then `R` is left coherent. -/
theorem _root_.CategoryTheory.IsPushout.isCoherentRing [IsCoherentRing A] [IsCoherentRing B]
    [IsNoetherianRing C]
    (sq : IsPushout (RingCat.ofHom f) (RingCat.ofHom g) (RingCat.ofHom i) (RingCat.ofHom j))
    [Module.BalancedFlat Aᵐᵒᵖ (Scalars i)] [Module.BalancedFlat Bᵐᵒᵖ (Scalars j)]
    [Module.BalancedFlat Cᵐᵒᵖ (Scalars (i.comp f))] : IsCoherentRing R :=
  isCoherentRing_iff_forall_balancedFlat_pi.mpr (balancedFlat_pi_of_isPushout sq)

end Pushout

end TauCeti
