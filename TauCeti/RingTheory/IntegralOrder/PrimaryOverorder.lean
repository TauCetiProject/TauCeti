/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.RingTheory.IntegralOrder.LocalMaximality
import Mathlib.GroupTheory.PGroup
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.RingTheory.Localization.Defs

/-!
# Finite overorders and localization at one element

For an embedded order `Λ`, finite overrings inside `Λ[1/π]` may be tested in any ambient
algebra in which `π` is a unit. The corresponding overorders `Γ` are those for which a
single power of `π` carries `Γ` into `Λ`. For a full order over a discrete valuation ring this
condition is automatic for every finite overorder when `π` is a uniformizer.

A proper finite overorder with quotient killed by some power of `π` has a proper intermediate
overorder whose quotient is killed by `π` itself. This gives a test for maximality using only
overorders contained in `π⁻¹Λ`.

Over the integers, this is the ambient-algebra description of the finite `p`-primary
overorders used in Bhargava, Shankar and Tsimerman, *On the Davenport–Heilbronn theorems
and second order terms*, §3, Lemma 13.
-/

public section

namespace TauCeti.IntegralOrder

variable {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
  {Λ : Subalgebra R E} {π : R}

private theorem exists_awayLift (hπ : IsUnit (algebraMap R E π)) :
    ∃ f : Localization.Away (algebraMap R Λ π) →ₐ[Λ] E, Function.Injective f ∧
      ∀ x : E, x ∈ f.range ↔ ∃ n : ℕ, π ^ n • x ∈ Λ := by
  let f : Localization.Away (algebraMap R Λ π) →ₐ[Λ] E :=
    IsLocalization.Away.liftAlgHom (algebraMap R Λ π) (f := Algebra.ofId Λ E)
      (by simpa [← IsScalarTower.algebraMap_apply] using hπ)
  have hu (y : Submonoid.powers (algebraMap R Λ π)) :
      IsUnit ((y : Λ) : E) := by
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 y.property
    rw [← hn]
    simpa [← IsScalarTower.algebraMap_apply] using hπ.pow n
  have hπmap : (Algebra.ofId Λ E).toRingHom (algebraMap R Λ π) = algebraMap R E π :=
    Λ.val.commutes π
  refine ⟨f, IsLocalization.lift_injective_of_injective hu Subtype.val_injective, fun x ↦ ?_⟩
  refine (IsLocalization.mem_range_lift_iff (S := Localization.Away (algebraMap R Λ π))
    (g := (Algebra.ofId Λ E).toRingHom) (v := x) hu).trans ?_
  constructor
  · rintro ⟨⟨_, n, rfl⟩, y, hy⟩
    have hy' : (y : E) = π ^ n • x := by
      rw [map_pow, hπmap] at hy
      rwa [Algebra.smul_def, map_pow]
    exact ⟨n, hy' ▸ y.property⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨_, n, rfl⟩, ⟨_, hn⟩, by simp [Algebra.smul_def]⟩

/-- An embedded algebra is maximal at `π` if and only if every finite overorder in the ambient
algebra whose quotient by it is killed by a power of `π` is trivial. The ambient algebra only
needs to invert `π`. -/
theorem isMaximalAt_iff_forall_finite_overorder_pow_smul_mem (hπ : IsUnit (algebraMap R E π)) :
    IsMaximalAt π Λ ↔ ∀ Γ : Subalgebra R E, Λ ≤ Γ → Module.Finite R Γ →
      (∃ n : ℕ, ∀ x ∈ Γ, π ^ n • x ∈ Λ) → Γ = Λ := by
  obtain ⟨f, hf, hrange⟩ := exists_awayLift (Λ := Λ) hπ
  let S := Localization.Away (algebraMap R Λ π)
  let g := f.restrictScalars R
  have hg : Function.Injective g := hf
  have hg₀ (a : Λ) : g (algebraMap Λ S a) = (a : E) := f.commutes a
  have hbot : ((⊥ : Subalgebra Λ S).restrictScalars R).map g = Λ := by
    ext x
    simp only [Subalgebra.mem_map, Subalgebra.mem_restrictScalars, Algebra.mem_bot]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [hg₀]
      exact a.property
    · intro hx
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, hg₀ ⟨x, hx⟩⟩
  rw [isMaximalAt_iff]
  constructor
  · intro h Γ hΛ hΓ hpow
    obtain ⟨n, hn⟩ := hpow
    let B : Subalgebra Λ S :=
      { Γ.comap g with
        algebraMap_mem' := fun a ↦ (Γ.mem_comap g _).2 (by
          rw [hg₀]
          exact hΛ a.property) }
    have hmap : (B.restrictScalars R).map g = Γ :=
      Subalgebra.map_comap_eq_self (fun x hx ↦ (hrange x).2 ⟨n, hn x hx⟩)
    have hB : Module.Finite R B := by
      let : Module.Finite R ((B.restrictScalars R).map g) := hmap ▸ hΓ
      exact .equiv (Subalgebra.equivMapOfInjective (B.restrictScalars R) g hg).symm.toLinearEquiv
    rw [← hmap, h B hB, hbot]
  · intro h B hB
    let Γ := (B.restrictScalars R).map g
    have hΛ : Λ ≤ Γ := hbot ▸ Subalgebra.map_mono
      (fun _ hx ↦ (bot_le : (⊥ : Subalgebra Λ S) ≤ B) hx)
    have hΓ : Module.Finite R Γ :=
      let : Module.Finite R (B.restrictScalars R) := hB
      .equiv (Subalgebra.equivMapOfInjective (B.restrictScalars R) g hg).toLinearEquiv
    let P : Submodule R Γ := Λ.toSubmodule.comap Γ.val.toLinearMap
    have ht : Module.IsTorsion' (Γ ⧸ P) (Submonoid.powers π) := by
      apply (Submodule.isTorsion'_powers_iff π).2
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P q
      obtain ⟨y, _, hy⟩ := Subalgebra.mem_map.1 x.property
      obtain ⟨n, hn⟩ := (hrange x).1 (hy ▸ g.mem_range_self y)
      exact ⟨n, Submodule.Quotient.mk_smul P (π ^ n) x ▸ (Submodule.Quotient.mk_eq_zero P).2 hn⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := ht.exists_isTorsionBy_of_finite
    have hpow (x : E) (hx : x ∈ Γ) : π ^ n • x ∈ Λ :=
      (Module.isTorsionBy_quotient_iff P _).1 hn ⟨x, hx⟩
    apply Subalgebra.restrictScalars_injective R
    exact (Subalgebra.map_injective hg) ((h Γ hΛ hΓ ⟨n, hpow⟩).trans hbot.symm)

/-- A proper finite overorder of a finite algebra, with quotient killed by a power of `π`,
contains a proper finite intermediate overorder whose quotient is killed by `π`. -/
theorem exists_lt_finite_overorder_smul_mem [Module.Finite R Λ]
    {Γ : Subalgebra R E} (hlt : Λ < Γ) (hΓ : Module.Finite R Γ)
    (hpow : ∃ n : ℕ, ∀ x ∈ Γ, π ^ n • x ∈ Λ) :
    ∃ Δ : Subalgebra R E, Λ < Δ ∧ Δ ≤ Γ ∧ Module.Finite R Δ ∧ ∀ x ∈ Δ, π • x ∈ Λ := by
  classical
  have hn₀ : Nat.find hpow ≠ 0 := by
    intro hn
    have h := Nat.find_spec hpow
    rw [hn] at h
    exact hlt.not_ge (fun x hx ↦ by simpa using h x hx)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hnext : ∀ x ∈ Γ, π ^ (n + 1) • x ∈ Λ := by
    simpa only [hn] using Nat.find_spec hpow
  let f : E →ₗ[R] E := DistribSMul.toLinearMap R E (π ^ n)
  let M := Λ.toSubmodule ⊔ Γ.toSubmodule.map f
  have hsplit (x : E) :
      x ∈ M ↔ ∃ a ∈ Λ, ∃ b ∈ Γ, a + π ^ n • b = x := by
    simp only [M, Submodule.mem_sup, Submodule.mem_map, Subalgebra.mem_toSubmodule]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, f b, ⟨b, hb, rfl⟩, rfl⟩
  let Δ : Subalgebra R E :=
    { M with
      algebraMap_mem' := fun r ↦ Submodule.mem_sup_left (Λ.algebraMap_mem r)
      mul_mem' := by
        intro x y hx hy
        obtain ⟨a, ha, b, hb, rfl⟩ := (hsplit x).1 hx
        obtain ⟨c, hc, d, hd, rfl⟩ := (hsplit y).1 hy
        refine (hsplit _).2 ⟨a * c, Λ.mul_mem ha hc, a * d + b * c + π ^ n • (b * d), ?_, ?_⟩
        · exact Γ.add_mem (Γ.add_mem (Γ.mul_mem (hlt.le ha) hd) (Γ.mul_mem hb (hlt.le hc)))
            (Γ.smul_mem (Γ.mul_mem hb hd) _)
        · simp only [Algebra.smul_def]
          ring }
  have hle : Λ ≤ Δ := fun _ hx ↦ Submodule.mem_sup_left hx
  refine ⟨Δ, lt_of_le_of_ne hle ?_, ?_, ?_, ?_⟩
  · intro heq
    refine Nat.not_lt_of_ge (Nat.find_min' hpow (m := n) ?_) (by omega)
    intro x hx
    have hx' : f x ∈ Δ := Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)
    exact heq ▸ hx'
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := (hsplit x).1 hx
    exact Γ.add_mem (hlt.le ha) (Γ.smul_mem hb _)
  · exact Module.Finite.iff_fg.2
      ((Module.Finite.iff_fg.1 inferInstance : Λ.toSubmodule.FG).sup
        ((Module.Finite.iff_fg.1 hΓ).map f))
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := (hsplit x).1 hx
    rw [smul_add, smul_smul, ← pow_succ']
    exact Λ.add_mem (Λ.smul_mem ha _) (hnext b hb)

/-- For a finite embedded algebra, it suffices to test overorders whose quotient is killed by
`π` when deciding maximality at `π`. -/
theorem isMaximalAt_iff_forall_finite_overorder_smul_mem [Module.Finite R Λ]
    (hπ : IsUnit (algebraMap R E π)) :
    IsMaximalAt π Λ ↔ ∀ Γ : Subalgebra R E, Λ ≤ Γ → Module.Finite R Γ →
      (∀ x ∈ Γ, π • x ∈ Λ) → Γ = Λ := by
  rw [isMaximalAt_iff_forall_finite_overorder_pow_smul_mem hπ]
  refine ⟨fun h Γ hle hΓ hsmul ↦ h Γ hle hΓ ⟨1, by simpa using hsmul⟩, ?_⟩
  intro h Γ hle hΓ hpow
  by_contra hne
  obtain ⟨Δ, hlt, _, hΔ, hsmul⟩ :=
    exists_lt_finite_overorder_smul_mem (lt_of_le_of_ne hle (Ne.symm hne)) hΓ hpow
  exact hlt.ne (h Δ hlt.le hΔ hsmul).symm

section Int

variable {A : Type*} [CommRing A] {Λ : Subalgebra ℤ A} {p : ℕ}

/-- An integral order in an ambient ring where `p` is a unit is maximal at the prime `p` exactly
when it has no proper finite overorder of `p`-power additive index. -/
theorem isMaximalAt_iff_forall_finite_overorder_relIndex (hp : p.Prime) (hu : IsUnit (p : A)) :
    IsMaximalAt (p : ℤ) Λ ↔ ∀ Γ : Subalgebra ℤ A, Λ ≤ Γ → Module.Finite ℤ Γ →
      (∃ n : ℕ, Λ.toSubmodule.toAddSubgroup.relIndex Γ.toSubmodule.toAddSubgroup = p ^ n) →
      Γ = Λ := by
  rw [isMaximalAt_iff_forall_finite_overorder_pow_smul_mem (by simpa using hu)]
  refine forall_congr' fun Γ ↦ forall_congr' fun _ ↦ forall_congr' fun hΓ ↦ ?_
  let L : Submodule ℤ Γ := Λ.toSubmodule.comap Γ.val.toLinearMap
  let Q := Γ ⧸ L
  have hsmul (n : ℕ) : (∀ x ∈ Γ, (p : ℤ) ^ n • x ∈ Λ) ↔ ∀ q : Q, p ^ n • q = 0 := by
    have hmem : (∀ x ∈ Γ, (p : ℤ) ^ n • x ∈ Λ) ↔ ∀ x : Γ, (p : ℤ) ^ n • x ∈ L :=
      ⟨fun h x ↦ h x x.property, fun h x hx ↦ h ⟨x, hx⟩⟩
    rw [hmem, ← Module.isTorsionBy_quotient_iff]
    simp only [Module.IsTorsionBy, ← Int.natCast_pow, natCast_zsmul]
    exact ⟨fun h q ↦ @h q, fun h q ↦ h q⟩
  have hindex : Λ.toSubmodule.toAddSubgroup.relIndex Γ.toSubmodule.toAddSubgroup = Nat.card Q :=
    (Submodule.natCard_quotient_submoduleOf Λ.toSubmodule Γ.toSubmodule).symm
  have : Fact p.Prime := ⟨hp⟩
  simp only [hindex, hsmul]
  refine imp_congr (⟨?_, ?_⟩ : (∃ n : ℕ, ∀ q : Q, p ^ n • q = 0) ↔
    ∃ n : ℕ, Nat.card Q = p ^ n) Iff.rfl
  · rintro ⟨n, hn⟩
    have ht : Module.IsTorsion ℤ Q := fun q ↦
      ⟨⟨(p : ℤ) ^ n, mem_nonZeroDivisors_of_ne_zero
          (pow_ne_zero n (Int.natCast_ne_zero.mpr hp.ne_zero))⟩,
        by simpa only [Submonoid.mk_smul, ← Int.natCast_pow, natCast_zsmul] using hn q⟩
    have : Finite Q := ht.finite
    exact IsAddPGroup.iff_card.1 (isAddPGroup_iff_exists_pow_nsmul_eq_zero.2 ⟨n, hn⟩)
  · rintro ⟨n, hn⟩
    exact ⟨n, fun q ↦ hn ▸ card_nsmul_eq_zero'⟩

end Int

variable {K : Type*} [CommRing K] [Algebra R K] [Algebra K E] [IsScalarTower R K E]

/-- If `K` is the localization of `R` away from `π`, maximality at `π` is maximality among
full orders in the ambient `K`-algebra. In particular this applies to a discrete valuation ring
at a uniformizer and its fraction field. -/
theorem IsOrder.isMaximalAt_iff_isMaximalOrder [IsLocalization.Away π K] (hΛ : IsOrder K Λ) :
    IsMaximalAt π Λ ↔ IsMaximalOrder K Λ := by
  have hu : IsUnit (algebraMap R E π) := by
    rw [IsScalarTower.algebraMap_apply R K E]
    exact (IsLocalization.Away.algebraMap_isUnit (S := K) π).map (algebraMap K E)
  rw [isMaximalAt_iff_forall_finite_overorder_pow_smul_mem hu]
  refine ⟨fun h ↦ ⟨hΛ, fun Γ hΓ hle ↦ ?_⟩, fun h Γ hle hΓ _ ↦ ?_⟩
  · have hspan : (Γ : Set E) ⊆ Submodule.span K (Λ : Set E) := by
      rw [hΛ.span_eq_top]
      exact fun _ _ ↦ Submodule.mem_top
    have hfg : Γ.toSubmodule.FG := Module.Finite.iff_fg.1 hΓ.finite
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
      hfg.exists_smul_mem_of_le_span (F := K) (M := Λ.toSubmodule) (Submonoid.powers π) hspan
    exact (h Γ hle hΓ.finite ⟨n, hn⟩).le
  · exact (h.eq_of_le (hΛ.of_le hle) hle).symm

end TauCeti.IntegralOrder
