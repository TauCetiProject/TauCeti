/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Massey.Dwyer

/-!
# Continuous Massey products with trivial coefficients

For a topological monoid acting trivially on a topological ring, each degree-one class has a
unique cocycle representative. The Massey product of a family of such classes is a set in
degree two. Its elements are the classes of the values of all defining systems for those
representatives. Pullback sends values to values, but the source monoid can admit more systems.

We use Kraines' sign convention as in Harpaz and Wittenberg, *The Massey vanishing conjecture
for number fields*, Introduction, footnote 1. In particular the two-fold product is the
singleton consisting of the negative cup product.
-/

public section

namespace TauCeti.ContCohomology

variable {Γ Δ : Type*} [Monoid Γ] [TopologicalSpace Γ] [Monoid Δ] [TopologicalSpace Δ]
  {R : Type*} [Ring R] [TopologicalSpace R] {n : ℕ} {χ : Fin n → Γ → R}

namespace DefiningSystem

/-- A defining system has a continuous cocycle as its value, even for nondiscrete coefficients. -/
theorem value_mem_Z2 [NeZero n] [IsTopologicalRing R] [DistribSMul Γ R]
    (htriv : ∀ (g : Γ) (r : R), g • r = r) (D : DefiningSystem Γ R n χ) :
    D.value ∈ Z2 Γ R := by
  refine mem_Z2_iff.2 ⟨?_, fun g h k ↦ ?_⟩
  · have hv : D.value = fun x : Γ × Γ ↦
        -∑ i ∈ Finset.Ioo 0 (Fin.last n), D.entry 0 i x.1 * D.entry i (Fin.last n) x.2 :=
      funext fun x ↦ D.value_apply x.1 x.2
    rw [hv]
    exact (continuous_finsetSum _ fun i _ ↦
      ((D.continuous_entry 0 i).comp continuous_fst).mul
        ((D.continuous_entry i _).comp continuous_snd)).neg
  · -- Only the algebraic factor set identity is needed, independently of the quotient topology.
    simp only [D.value_eq_neg_toAdd_cornerFactorSet, map_mul, htriv, ← neg_add,
      UpperUnitriangularGroup.toAdd_cornerFactorSet_cocycle]

end DefiningSystem

variable [IsTopologicalRing R] [DistribMulAction Γ R] [ContinuousSMul Γ R] [ContinuousMul Γ]
  (htriv : ∀ (g : Γ) (r : R), g • r = r) [NeZero n]

/-- The Massey product of degree-one continuous cohomology classes with trivial coefficients.
The adjacent entries represent the specified classes. All possible values are retained. -/
def masseyProduct (α : Fin n → H1 Γ R) : Set (H2 Γ R) :=
  {x | ∃ a : Fin n → Z1 Γ R, (∀ i, H1pi Γ R (a i) = α i) ∧
    ∃ D : DefiningSystem Γ R n (fun i ↦ a i), H2pi Γ R ⟨_, D.value_mem_Z2 htriv⟩ = x}

theorem mem_masseyProduct {α : Fin n → H1 Γ R} {x : H2 Γ R} :
    x ∈ masseyProduct htriv α ↔ ∃ a : Fin n → Z1 Γ R, (∀ i, H1pi Γ R (a i) = α i) ∧
      ∃ D : DefiningSystem Γ R n (fun i ↦ a i), H2pi Γ R ⟨_, D.value_mem_Z2 htriv⟩ = x :=
  Iff.rfl

/-- For given representatives it suffices to vary the defining system alone. -/
theorem mem_masseyProduct_mk (hχ : ∀ i, χ i ∈ Z1 Γ R) {x : H2 Γ R} :
    x ∈ masseyProduct htriv (fun i ↦ H1pi Γ R ⟨_, hχ i⟩) ↔
      ∃ D : DefiningSystem Γ R n χ, H2pi Γ R ⟨_, D.value_mem_Z2 htriv⟩ = x := by
  rw [mem_masseyProduct]
  refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun h ↦ ⟨fun i ↦ ⟨_, hχ i⟩, fun _ ↦ rfl, h⟩⟩
  have he : (fun i ↦ (a i : Γ → R)) = χ := by
    funext i
    have hi := H1pi_eq_iff.mp (ha i)
    rwa [B1_eq_bot_of_smul_eq_self htriv, AddSubgroup.mem_bot, sub_eq_zero] at hi
  rwa [he] at h

private theorem masseyProduct_mk_eq_range (hχ : ∀ i, χ i ∈ Z1 Γ R) :
    masseyProduct htriv (fun i ↦ H1pi Γ R ⟨_, hχ i⟩) =
      Set.range (fun D : DefiningSystem Γ R n χ ↦ H2pi Γ R ⟨_, D.value_mem_Z2 htriv⟩) :=
  Set.ext fun _ ↦ mem_masseyProduct_mk htriv hχ

/-- Definedness means nonemptiness of the set of values. -/
theorem masseyDefined_iff_masseyProduct_nonempty (hχ : ∀ i, χ i ∈ Z1 Γ R) :
    MasseyDefined χ ↔ (masseyProduct htriv (fun i ↦ H1pi Γ R ⟨_, hχ i⟩)).Nonempty := by
  rw [masseyDefined_iff, masseyProduct_mk_eq_range htriv hχ, Set.range_nonempty_iff_nonempty]

/-- A value represents zero precisely when it admits a continuous primitive. -/
theorem DefiningSystem.H2pi_value_eq_zero_iff (D : DefiningSystem Γ R n χ) :
    H2pi Γ R ⟨_, D.value_mem_Z2 htriv⟩ = 0 ↔
      ∃ f : Γ → R, Continuous f ∧ ∀ g h : Γ, D.value (g, h) = f h - f (g * h) + f g := by
  refine H2pi_eq_zero_iff.trans (mem_B2_iff'.trans ?_)
  simp only [htriv, eq_comm]

/-- The primitive criterion for Massey vanishing is membership of zero in the product. -/
theorem masseyContainsZero_iff_zero_mem_masseyProduct (hχ : ∀ i, χ i ∈ Z1 Γ R) :
    MasseyContainsZero χ ↔ 0 ∈ masseyProduct htriv (fun i ↦ H1pi Γ R ⟨_, hχ i⟩) := by
  simp only [masseyContainsZero_iff, mem_masseyProduct_mk htriv hχ,
    DefiningSystem.H2pi_value_eq_zero_iff htriv]

section Pullback

variable [DistribMulAction Δ R] [ContinuousSMul Δ R] [ContinuousMul Δ]
  (hΔ : ∀ (g : Δ) (r : R), g • r = r) (φ : Δ →ₜ* Γ)

/-- Pulling back the class of a value gives the class of the pulled-back system's value. -/
theorem DefiningSystem.explicitMap2_value (D : DefiningSystem Γ R n χ) :
    explicitMap2 Γ R Δ R φ (AddMonoidHom.id R) continuous_id
      (by simp only [AddMonoidHom.id_apply, htriv, hΔ, implies_true])
      (H2pi Γ R ⟨_, D.value_mem_Z2 htriv⟩) =
        H2pi Δ R ⟨_, (D.comap φ).value_mem_Z2 hΔ⟩ := by
  refine (explicitMap2_mk _ _ _ _ _ _ _ _ _).trans (congrArg (H2pi Δ R) (Subtype.ext ?_))
  funext ⟨g, h⟩
  simp only [cocyclesMap2_apply, AddMonoidHom.id_apply, D.value_comap]

/-- Restriction sends the Massey product into the product of the restricted classes. -/
theorem mapsTo_masseyProduct (α : Fin n → H1 Γ R) :
    Set.MapsTo (explicitMap2 Γ R Δ R φ (AddMonoidHom.id R) continuous_id
      (by simp only [AddMonoidHom.id_apply, htriv, hΔ, implies_true])) (masseyProduct htriv α)
      (masseyProduct hΔ fun i ↦ explicitMap1 Γ R Δ R φ (AddMonoidHom.id R) continuous_id
        (by simp only [AddMonoidHom.id_apply, htriv, hΔ, implies_true]) (α i)) := by
  intro x hx
  obtain ⟨a, ha, D, rfl⟩ := (mem_masseyProduct htriv).1 hx
  have he : ∀ g : Δ, ∀ r : R, AddMonoidHom.id R (φ g • r) = g • AddMonoidHom.id R r := by
    simp only [AddMonoidHom.id_apply, htriv, hΔ, implies_true]
  let b := cocyclesMap1 Γ R Δ R φ (AddMonoidHom.id R) continuous_id he
  refine (mem_masseyProduct hΔ).2 ⟨fun i ↦ b (a i), ?_, ?_⟩
  · intro i
    rw [← ha i]
    exact (explicitMap1_mk Γ R Δ R φ _ _ he (a i)).symm
  · have hb : (fun i ↦ (b (a i) : Δ → R)) = fun i ↦ (a i : Γ → R) ∘ φ := by
      funext i g
      exact cocyclesMap1_apply Γ R Δ R φ _ _ he (a i) g
    rw [hb]
    exact ⟨D.comap φ, (D.explicitMap2_value htriv hΔ φ).symm⟩

end Pullback

private theorem masseyProduct_eq_singleton_of_forall (a : Fin n → Z1 Γ R) (x : H2 Γ R)
    (hne : Nonempty (DefiningSystem Γ R n fun i ↦ a i))
    (hv : ∀ D : DefiningSystem Γ R n fun i ↦ a i, H2pi Γ R ⟨_, D.value_mem_Z2 htriv⟩ = x) :
    masseyProduct htriv (fun i ↦ H1pi Γ R (a i)) = {x} := by
  rw [masseyProduct_mk_eq_range htriv (fun i ↦ (a i).property)]
  exact Set.range_eq_singleton hv

/-- The one-fold product consists of zero alone, since the corner sum is empty. -/
@[simp]
theorem masseyProduct_one (α : Fin 1 → H1 Γ R) : masseyProduct htriv α = {0} := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective.comp_left α
  refine masseyProduct_eq_singleton_of_forall htriv a 0
    (DefiningSystem.nonempty_one (mem_Z1_iff.mp (a 0).property).1) fun D ↦ ?_
  exact (congrArg (H2pi Γ R) (Subtype.ext D.value_one)).trans (map_zero _)

section Pair

namespace DefiningSystem

variable {G : Type*} [Mul G] [TopologicalSpace G] {A : Type*} [Ring A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [DistribSMul G A] {ξ : Fin 2 → G → A}

/-- Every pair of continuous cocycles admits a defining system. -/
theorem nonempty_two (htriv : ∀ (g : G) (r : A), g • r = r)
    (hξ : ∀ i, ξ i ∈ Z1 G A) : Nonempty (DefiningSystem G A 2 ξ) := by
  refine ⟨⟨![![0, ξ 0, 0], ![0, 0, ξ 1], ![0, 0, 0]], ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Matrix.cons_val] <;>
      first | exact continuous_const | exact (mem_Z1_iff.mp (hξ 0)).1
            | exact (mem_Z1_iff.mp (hξ 1)).1
  · intro i
    fin_cases i <;> simp
  · intro i j hij hc g h
    have cases : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 := by revert i j; decide
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Matrix.cons_val]
    · rw [show Finset.Ioo (0 : Fin 3) 1 = ∅ by decide, Finset.sum_empty, add_zero]
      exact map_mul_of_smul_eq_self_of_mem_Z1 (hξ 0) (htriv g) h
    · rw [show Finset.Ioo (1 : Fin 3) 2 = ∅ by decide, Finset.sum_empty, add_zero]
      exact map_mul_of_smul_eq_self_of_mem_Z1 (hξ 1) (htriv g) h
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Matrix.cons_val] <;>
      exact absurd hij (by decide)

end DefiningSystem

/-- The two-fold Massey product is the singleton containing the negative cup product. -/
@[simp]
theorem masseyProduct_two (α : Fin 2 → H1 Γ R) :
    masseyProduct htriv α = {(-explicitCup11 Γ R R R AddMonoidHom.mul continuous_mul
      (by simp only [htriv, implies_true]) (α 0) (α 1))} := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective.comp_left α
  refine masseyProduct_eq_singleton_of_forall htriv a _
    (DefiningSystem.nonempty_two htriv (fun i ↦ (a i).property)) fun D ↦ ?_
  dsimp only [Function.comp_apply]
  rw [explicitCup11_mk Γ R R R AddMonoidHom.mul continuous_mul
    (by simp only [htriv, implies_true]) (a 0) (a 1)]
  refine (congrArg (H2pi Γ R) (Subtype.ext ?_)).trans (map_neg (H2pi Γ R) _)
  funext ⟨g, h⟩
  simp only [AddSubgroup.coe_neg, Pi.neg_apply, D.value_two, htriv, AddMonoidHom.mul_apply]

end Pair

end TauCeti.ContCohomology
