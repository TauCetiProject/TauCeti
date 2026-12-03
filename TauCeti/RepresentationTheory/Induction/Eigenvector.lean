/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import Mathlib.GroupTheory.OrderOfElement
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Extracting subgroup eigenvectors from induced class-function sums

For a finite group `G`, a subgroup `S ≤ G`, a representation `ρ : Representation A G V` over a
commutative semiring `A`, and a conjugation-invariant `f : S → A`, expanding
`Nat.card S • S.indClassFun f g` expresses `Nat.card S • ∑ g, S.indClassFun f g • ρ g v` as
`∑ x, ρ x⁻¹ (∑ s : S, f s • ρ (s * x) v)`. For `f s = (ψ s⁻¹ : A)` with `ψ : S →* Aˣ`, each inner
sum is an `S`-eigenvector of character `ψ` in the `G`-cyclic span of `v`, yielding a nonzero
`S`-eigenvector whenever the induced-character sum does not vanish (and over `ℂ`, the
conjugate-weighted form), as well as the lift along `π : K →* G` with a section when `π.ker` fixes
`v`. Adapted from `New.exists_reindexGL_apply_eq_smul_of_finsum_ne_zero` in
`src/Lib/LocalGL/Iwahori/SortedExponents.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace Representation

/-- Expanding `Nat.card S • S.indClassFun f` expresses the weighted group average
`Nat.card S • ∑ g : G, S.indClassFun f g • ρ g v` as a sum of translated coset averages over `S`.
-/
theorem natCard_nsmul_sum_indClassFun_smul {A G V : Type*} [CommSemiring A] [Group G]
    [Fintype G] [AddCommMonoid V] [Module A V] (ρ : Representation A G V)
    (S : Subgroup G) [Fintype S] {f : S → A} (hf : ∀ y s, f (s * y * s⁻¹) = f y) (v : V) :
    Nat.card S • ∑ g : G, S.indClassFun f g • ρ g v =
      ∑ x : G, ρ x⁻¹ (∑ s : S, f s • ρ (s * x) v) := by
  classical
  calc Nat.card S • ∑ g : G, S.indClassFun f g • ρ g v
      = ∑ g : G, (Nat.card S • S.indClassFun f g) • ρ g v := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun g _ ↦ (smul_assoc _ _ _).symm
    _ = ∑ x : G, ∑ g : G,
          (if h : x⁻¹ * g * x ∈ S then f ⟨x⁻¹ * g * x, h⟩ else 0) • ρ g v := by
        simp_rw [Subgroup.natCard_nsmul_indClassFun S hf, Finset.sum_smul]; exact Finset.sum_comm
    _ = ∑ x : G, ∑ g : G, if h : g ∈ S then f ⟨g, h⟩ • ρ (x * g * x⁻¹) v else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦
          (Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ fun g ↦ ?_).symm
        simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
        have hconj : x⁻¹ * (x * g * x⁻¹) * x = g := by group
        simp only [hconj]; split_ifs with h <;> simp
    _ = ∑ x : G, ρ x (∑ s : S, f s • ρ (s * x⁻¹) v) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_dite, Finset.sum_const_zero, add_zero, map_sum]
        refine (Finset.sum_bij (fun (s : S) _ ↦ ⟨s.val, by simp [s.property]⟩)
          (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun a _ ↦ ⟨⟨a.val, (Finset.mem_filter.mp a.property).right⟩, Finset.mem_univ _, rfl⟩)
          fun s _ ↦ ?_).symm
        rw [map_smul, ← mul_apply_eq_comp, ← map_mul, mul_assoc]
    _ = ∑ x : G, ρ x⁻¹ (∑ s : S, f s • ρ (s * x) v) :=
        Fintype.sum_equiv (Equiv.inv G) _ _ fun x ↦ by simp

/-- For a linear character `ψ : S →* Aˣ` of a finite subgroup `S ≤ G`, the coset average
`∑ s : S, (ψ s⁻¹ : A) • ρ (s * x) v` is an `S`-eigenvector with character `ψ`. -/
theorem apply_sum_subgroup_inv_smul {A G V : Type*} [CommSemiring A] [Group G]
    [AddCommMonoid V] [Module A V] (ρ : Representation A G V)
    (S : Subgroup G) [Fintype S] (ψ : S →* Aˣ) (x : G) (v : V) (h : S) :
    ρ h (∑ s : S, (ψ s⁻¹ : A) • ρ (s * x) v) =
      (ψ h : A) • ∑ s : S, (ψ s⁻¹ : A) • ρ (s * x) v := by
  rw [map_sum, Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun s ↦ ?_).symm
  simp only [Equiv.coe_mulLeft, map_smul, ← mul_apply_eq_comp, smul_smul, Subgroup.coe_mul,
    Subgroup.coe_inv, mul_inv_rev, inv_inv, map_mul, Units.val_mul,
    mul_comm (ψ s⁻¹ : A) (ψ h : A)]
  simp only [← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]

/-- If `Nat.card S • ∑ g : G, S.indClassFun (fun s ↦ (ψ s⁻¹ : A)) g • ρ g v ≠ 0`, then the
`G`-cyclic span of `v` contains a nonzero `S`-eigenvector with character `ψ`. -/
theorem exists_mem_span_ne_zero_and_apply_eq_smul_of_natCard_nsmul_sum_indClassFun_ne_zero
    {A G V : Type*} [CommSemiring A] [Group G] [Fintype G] [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) (S : Subgroup G) (ψ : S →* Aˣ) {v : V}
    (hv : Nat.card S • ∑ g : G, S.indClassFun (fun s ↦ (ψ s⁻¹ : A)) g • ρ g v ≠ 0) :
    ∃ y ∈ Submodule.span A (Set.range fun g : G ↦ ρ g v),
      y ≠ 0 ∧ ∀ h : S, ρ h y = (ψ h : A) • y := by
  let _ := Fintype.ofFinite S
  have hconj : ∀ y s : S, (ψ (s * y * s⁻¹)⁻¹ : A) = (ψ y⁻¹ : A) := fun y s ↦ by
    simp [mul_inv_rev, mul_assoc]
  rw [natCard_nsmul_sum_indClassFun_smul ρ S hconj v] at hv
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  refine ⟨∑ s : S, (ψ s⁻¹ : A) • ρ (s * x) v, ?_, fun h0 ↦ hx (by rw [h0, map_zero]),
    apply_sum_subgroup_inv_smul ρ S ψ x v⟩
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s * x, rfl⟩)

/-- If `π.ker` fixes `v`, then elements of `K` with the same image under `π : K →* G` act
identically on the `K`-cyclic span of `v`. -/
theorem apply_eq_of_mem_span_range_apply {A K G V : Type*} [Semiring A] [Group K] [Group G]
    [AddCommMonoid V] [Module A V] (ρ : Representation A K V) (π : K →* G)
    {v : V} (hker : ∀ k ∈ π.ker, ρ k v = v) {k₁ k₂ : K} (h : π k₁ = π k₂)
    {x : V} (hx : x ∈ Submodule.span A (Set.range fun k : K ↦ ρ k v)) :
    ρ k₁ x = ρ k₂ x := by
  induction hx using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨k, rfl⟩ := hmem
    have hmem_ker : (k₂ * k)⁻¹ * (k₁ * k) ∈ π.ker := by simp [MonoidHom.mem_ker, h]
    calc ρ k₁ (ρ k v) = ρ (k₂ * k) (ρ ((k₂ * k)⁻¹ * (k₁ * k)) v) := by
          rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      _ = ρ k₂ (ρ k v) := by rw [hker _ hmem_ker, map_mul, mul_apply_eq_comp]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul _ _ _ ih => simp [ih]

/-- Given `π : K →* G` with a section `s` whose kernel fixes `v`, `ρ` restricted to the
`K`-cyclic span of `v` descends to a `G`-representation acting by `ρ (s g)`. -/
def descendSpanRange {A K G V : Type*} [CommSemiring A] [Group K] [Group G]
    [AddCommMonoid V] [Module A V] (ρ : Representation A K V) (π : K →* G)
    {s : G → K} (h_sec : ∀ g : G, π (s g) = g) {v : V} (hker : ∀ k ∈ π.ker, ρ k v = v) :
    Representation A G (Submodule.span A (Set.range fun k : K ↦ ρ k v)) where
  toFun g := (ρ (s g)).restrict fun _ hx ↦ ρ.apply_mem_span_range_apply v (s g) hx
  map_one' := LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    have h : π (s 1) = π 1 := by simp [h_sec]
    simpa using ρ.apply_eq_of_mem_span_range_apply π hker h hx
  map_mul' g₁ g₂ := LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    have h : π (s (g₁ * g₂)) = π (s g₁ * s g₂) := by simp [h_sec]
    simpa [← map_mul] using
      (ρ.apply_eq_of_mem_span_range_apply π hker h hx).trans (by rw [map_mul, mul_apply_eq_comp])

/-- The descended representation on the `K`-cyclic span of `v` acts by `ρ (s g)`. -/
@[simp]
theorem coe_descendSpanRange_apply {A K G V : Type*} [CommSemiring A] [Group K] [Group G]
    [AddCommMonoid V] [Module A V] (ρ : Representation A K V) (π : K →* G)
    {s : G → K} (h_sec : ∀ g : G, π (s g) = g) {v : V} (hker : ∀ k ∈ π.ker, ρ k v = v)
    (g : G) (x : Submodule.span A (Set.range fun k : K ↦ ρ k v)) :
    (ρ.descendSpanRange π h_sec hker g x : V) = ρ (s g) x :=
  (rfl)

/-- On the `K`-cyclic span of `v`, the descended representation at `π k` agrees with `ρ k`. -/
theorem coe_descendSpanRange_map_apply {A K G V : Type*} [CommSemiring A] [Group K] [Group G]
    [AddCommMonoid V] [Module A V] (ρ : Representation A K V) (π : K →* G)
    {s : G → K} (h_sec : ∀ g : G, π (s g) = g) {v : V} (hker : ∀ k ∈ π.ker, ρ k v = v)
    (k : K) (x : Submodule.span A (Set.range fun k : K ↦ ρ k v)) :
    (ρ.descendSpanRange π h_sec hker (π k) x : V) = ρ k x :=
  ρ.apply_eq_of_mem_span_range_apply π hker (h_sec (π k)) x.property

/-- Lifting eigenvector extraction along a homomorphism `π : K →* G` with a section `s`: if
`π.ker` fixes `v` and `Nat.card S • ∑ g, S.indClassFun (ψ⁻¹) g • ρ (s g) v ≠ 0`, then the
`K`-cyclic span of `v` contains a nonzero eigenvector on `S.comap π` of character `ψ ∘ π`. -/
theorem exists_mem_span_ne_zero_and_apply_comap_eq_smul_of_natCard_nsmul_sum_indClassFun_ne_zero
    {A K G V : Type*} [CommSemiring A] [Group K] [Group G] [Fintype G]
    [AddCommMonoid V] [Module A V] (ρ : Representation A K V) (π : K →* G)
    {s : G → K} (h_sec : ∀ g : G, π (s g) = g) (S : Subgroup G) (ψ : S →* Aˣ)
    {v : V} (hker : ∀ k ∈ π.ker, ρ k v = v)
    (hv : Nat.card S • ∑ g : G, S.indClassFun (fun h ↦ (ψ h⁻¹ : A)) g • ρ (s g) v ≠ 0) :
    ∃ y ∈ Submodule.span A (Set.range fun k : K ↦ ρ k v),
      y ≠ 0 ∧ ∀ (k : K) (hk : π k ∈ S), ρ k y = (ψ ⟨π k, hk⟩ : A) • y := by
  let ρ' := ρ.descendSpanRange π h_sec hker
  have hv' : Nat.card S • ∑ g : G, S.indClassFun (fun h ↦ (ψ h⁻¹ : A)) g •
      ρ' g ⟨v, Submodule.subset_span ⟨1, by simp⟩⟩ ≠ 0 :=
    fun h0 ↦ hv (by simpa [ρ'] using congrArg Subtype.val h0)
  obtain ⟨y, -, hy_ne, hy_eig⟩ :=
    exists_mem_span_ne_zero_and_apply_eq_smul_of_natCard_nsmul_sum_indClassFun_ne_zero ρ' S ψ hv'
  refine ⟨y.val, y.property, fun h0 ↦ hy_ne (Subtype.ext h0), fun k hk ↦ ?_⟩
  rw [← ρ.coe_descendSpanRange_map_apply π h_sec hker k y]
  exact congrArg Subtype.val (hy_eig ⟨π k, hk⟩)

/-- Complex conjugate-weighted form of
`exists_mem_span_ne_zero_and_apply_comap_eq_smul_of_natCard_nsmul_sum_indClassFun_ne_zero`. -/
theorem exists_mem_span_ne_zero_and_apply_comap_eq_smul_of_sum_star_indClassFun_ne_zero
    {K G V : Type*} [Group K] [Group G] [Fintype G] [AddCommMonoid V] [Module ℂ V]
    (ρ : Representation ℂ K V) (π : K →* G) {s : G → K} (h_sec : ∀ g : G, π (s g) = g)
    (S : Subgroup G) (ψ : S →* ℂˣ) {v : V} (hker : ∀ k ∈ π.ker, ρ k v = v)
    (hv : ∑ g : G, star (S.indClassFun (fun h ↦ (ψ h : ℂ)) g) • ρ (s g) v ≠ 0) :
    ∃ y ∈ Submodule.span ℂ (Set.range fun k : K ↦ ρ k v),
      y ≠ 0 ∧ ∀ (k : K) (hk : π k ∈ S), ρ k y = (ψ ⟨π k, hk⟩ : ℂ) • y := by
  have hstar : ∀ h : S, star (ψ h : ℂ) = (ψ h⁻¹ : ℂ) := fun h ↦ by
    have hnorm : ‖(ψ h : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
      (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one])
      (orderOf_pos h).ne'
    rw [map_inv, Units.val_inv_eq_inv_val, Complex.inv_eq_conj hnorm, Complex.star_def]
  have hind (g : G) :
      S.indClassFun (fun h ↦ (ψ h⁻¹ : ℂ)) g = star (S.indClassFun (fun h ↦ (ψ h : ℂ)) g) := by
    simp_rw [← hstar, Complex.star_def]
    exact congrFun (Subgroup.indClassFun_comp S (starRingEnd ℂ).toAddMonoidHom _) g
  refine exists_mem_span_ne_zero_and_apply_comap_eq_smul_of_natCard_nsmul_sum_indClassFun_ne_zero
    ρ π h_sec S ψ hker ?_
  simp_rw [hind, ← Nat.cast_smul_eq_nsmul ℂ, smul_ne_zero_iff]
  exact ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne', hv⟩

/-- Complex conjugate-weighted form of
`exists_mem_span_ne_zero_and_apply_eq_smul_of_natCard_nsmul_sum_indClassFun_ne_zero`. -/
theorem exists_mem_span_ne_zero_and_apply_eq_smul_of_sum_star_indClassFun_ne_zero
    {G V : Type*} [Group G] [Fintype G] [AddCommMonoid V] [Module ℂ V]
    (ρ : Representation ℂ G V) (S : Subgroup G) (ψ : S →* ℂˣ) {v : V}
    (hv : ∑ g : G, star (S.indClassFun (fun s ↦ (ψ s : ℂ)) g) • ρ g v ≠ 0) :
    ∃ y ∈ Submodule.span ℂ (Set.range fun g : G ↦ ρ g v),
      y ≠ 0 ∧ ∀ h : S, ρ h y = (ψ h : ℂ) • y :=
  let ⟨y, hm, hne, heig⟩ :=
    exists_mem_span_ne_zero_and_apply_comap_eq_smul_of_sum_star_indClassFun_ne_zero
      ρ (MonoidHom.id G) (fun _ ↦ rfl) S ψ
      (fun k hk ↦ by
        have hk1 : k = 1 := MonoidHom.mem_ker.mp hk
        rw [hk1, map_one, one_apply_eq_self]) hv
  ⟨y, hm, hne, fun h ↦ heig h.val h.property⟩

end Representation
