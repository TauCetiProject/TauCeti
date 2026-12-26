/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarTwist
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenKerHom.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.LocallyConstant

/-!
# Adically continuous matrix representations

Let `A` be a local ring with maximal ideal `𝔪` and `ρ : G →* GL n A` a matrix representation of
a topological monoid, such as the absolute Galois group of a number field with its Krull
topology. The representation is **adically continuous** if each matrix entry `g ↦ ρ(g)ᵢⱼ` is
continuous for the `𝔪`-adic topology on `A`. This is the continuity condition imposed on a lift
of a residual Galois representation to a complete local coefficient ring in deformation theory:
the coefficient ring may carry no topology of its own, and the adic topology is the one used.

When `A` carries a topology that is the `𝔪`-adic one, as `ℤ_p` does, adic continuity is ordinary
continuity of the matrix-valued map, and for a topological group `G` it is continuity of `ρ`
into `GL n A` with its topology as the unit group of `M_n(A)`. For a topological group `G` the
condition says that every reduction `G → GL n (A ⧸ 𝔪 ^ m)` has an open kernel. When `𝔪` is
nilpotent, for instance over a field or any Artinian local ring, the `𝔪`-adic topology is
discrete and adic continuity is the openness of the kernel of `ρ` itself. So the unipotent
representation `x ↦ !![1, x; 0, 1]` of a topological field is adically continuous only when the
field is discrete, although its entries are continuous for the topology of the field; over an
adic local ring such as `ℤ_p` it is adically continuous.

Adic continuity is preserved by restriction along continuous homomorphisms, by conjugation by an
invertible matrix, by change of coefficients along a local homomorphism (for instance reduction
to the residue field), and by twisting by an adically continuous character.

## Main definitions

* `MonoidHom.IsAdicallyContinuous ρ`: every matrix entry of `ρ` is continuous for the
  maximal-ideal-adic topology on the coefficient ring.

## Main results

* `MonoidHom.isAdicallyContinuous_iff_continuous_val`,
  `MonoidHom.isAdicallyContinuous_iff_continuous`: over a ring whose topology is the
  maximal-ideal-adic one, adic continuity is continuity into the matrices, and for a group with
  continuous inversion it is continuity into `GL n A`.
* `MonoidHom.isAdicallyContinuous_iff_forall_isOpen_ker`: for a topological group, adic
  continuity is the openness of the kernel of every reduction modulo a power of `𝔪`.
* `MonoidHom.isAdicallyContinuous_of_isOpen_ker`: a representation with open kernel is adically
  continuous.
* `MonoidHom.isAdicallyContinuous_iff_isOpen_ker`: over an Artinian local ring, in particular
  over a field, adic continuity is the openness of the kernel.
* `MonoidHom.IsAdicallyContinuous.comp`, `MonoidHom.isAdicallyContinuous_conj_comp_iff`,
  `MonoidHom.IsAdicallyContinuous.map`, `MonoidHom.IsAdicallyContinuous.scalarTwist`: stability
  under restriction, conjugation, local change of coefficients and twisting.
* `MonoidHom.isAdicallyContinuous_upperRightHom`,
  `MonoidHom.isAdicallyContinuous_upperRightHom_iff_discreteTopology`: the unipotent
  representation of an adic local ring is adically continuous, while over a topological Artinian
  local ring, in particular a field, it is adically continuous exactly when the ring is discrete.

## References

* F. Calegari, D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433, §3.1.
* B. Mazur, *An introduction to the deformation theory of Galois representations*, in *Modular
  forms and Fermat's last theorem* (Boston, 1995), Springer, 1997, 243–311, §1.
-/

public section

open IsLocalRing Matrix Topology

namespace MonoidHom

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [CommRing A] [IsLocalRing A]
  {G : Type*} [Monoid G] [TopologicalSpace G]

/-- A matrix representation `ρ : G →* GL n A` over a local ring is **adically continuous** if each
matrix entry `g ↦ ρ(g)ᵢⱼ` is continuous for the maximal-ideal-adic topology on `A`, whatever
topology `A` may otherwise carry. -/
def IsAdicallyContinuous (ρ : G →* GL n A) : Prop :=
  ∀ i j, Continuous[_, (maximalIdeal A).adicTopology] fun g ↦ (ρ g : Matrix n n A) i j

/-- Unfolding `MonoidHom.IsAdicallyContinuous`: every matrix entry is continuous for the
maximal-ideal-adic topology. -/
theorem isAdicallyContinuous_iff {ρ : G →* GL n A} :
    ρ.IsAdicallyContinuous ↔
      ∀ i j, Continuous[_, (maximalIdeal A).adicTopology] fun g ↦ (ρ g : Matrix n n A) i j :=
  Iff.rfl

/-- Over a ring whose topology is the maximal-ideal-adic one, adic continuity is continuity of
every matrix entry. -/
theorem isAdicallyContinuous_iff_forall_continuous_apply [TopologicalSpace A]
    (hA : IsAdic (maximalIdeal A)) {ρ : G →* GL n A} :
    ρ.IsAdicallyContinuous ↔ ∀ i j, Continuous fun g ↦ (ρ g : Matrix n n A) i j := by
  rw [isAdicallyContinuous_iff, hA]

/-- **Adic continuity is continuity into the matrices.** Over a ring whose topology is the
maximal-ideal-adic one, a representation is adically continuous exactly when `g ↦ ρ g` is
continuous into `M_n(A)` with the product topology. -/
theorem isAdicallyContinuous_iff_continuous_val [TopologicalSpace A]
    (hA : IsAdic (maximalIdeal A)) {ρ : G →* GL n A} :
    ρ.IsAdicallyContinuous ↔ Continuous fun g ↦ (ρ g : Matrix n n A) := by
  rw [isAdicallyContinuous_iff_forall_continuous_apply hA]
  exact ⟨continuous_matrix, fun h i j ↦ h.matrix_elem i j⟩

/-- **Adic continuity is continuity into `GL n A`.** Over a ring whose topology is the
maximal-ideal-adic one, a representation of a group with continuous inversion is adically
continuous exactly when it is continuous for the topology of `GL n A` as the unit group of
`M_n(A)`. -/
theorem isAdicallyContinuous_iff_continuous {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] [TopologicalSpace A] (hA : IsAdic (maximalIdeal A)) {ρ : G →* GL n A} :
    ρ.IsAdicallyContinuous ↔ Continuous ρ := by
  rw [isAdicallyContinuous_iff_forall_continuous_apply hA,
    ρ.continuous_iff_continuous_matrix_elem]

/-- The trivial representation is adically continuous. -/
@[simp]
theorem isAdicallyContinuous_one : (1 : G →* GL n A).IsAdicallyContinuous := by
  let _ : TopologicalSpace A := (maximalIdeal A).adicTopology
  exact fun _ _ ↦ continuous_const

/-- **Restriction preserves adic continuity**: the restriction of an adically continuous
representation along a continuous homomorphism, for instance to a closed subgroup such as a
decomposition group, is adically continuous. -/
theorem IsAdicallyContinuous.comp {ρ : G →* GL n A} (hρ : ρ.IsAdicallyContinuous)
    {H : Type*} [Monoid H] [TopologicalSpace H] {φ : H →* G} (hφ : Continuous φ) :
    (ρ.comp φ).IsAdicallyContinuous := by
  let _ : TopologicalSpace A := (maximalIdeal A).adicTopology
  exact fun i j ↦ (hρ i j).comp hφ

/-- Conjugating an adically continuous representation by an invertible matrix gives an adically
continuous representation. -/
theorem IsAdicallyContinuous.conj_comp {ρ : G →* GL n A} (hρ : ρ.IsAdicallyContinuous)
    (M : GL n A) : ((MulAut.conj M : GL n A →* GL n A).comp ρ).IsAdicallyContinuous := by
  let _ : TopologicalSpace A := (maximalIdeal A).adicTopology
  have : IsTopologicalRing A := (maximalIdeal A).nonarchimedean.toIsTopologicalRing
  rw [isAdicallyContinuous_iff_continuous_val rfl] at hρ ⊢
  simpa [MulAut.conj_apply] using (continuous_const.matrix_mul hρ).matrix_mul continuous_const

/-- **Adic continuity depends only on the strict equivalence class**: conjugating by an invertible
matrix neither creates nor destroys adic continuity. -/
@[simp]
theorem isAdicallyContinuous_conj_comp_iff {ρ : G →* GL n A} (M : GL n A) :
    ((MulAut.conj M : GL n A →* GL n A).comp ρ).IsAdicallyContinuous ↔ ρ.IsAdicallyContinuous := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj_comp M⟩
  convert h.conj_comp M⁻¹ using 1
  ext g : 1
  simp [MulAut.conj_apply, mul_assoc]

/-- **Change of coefficients along a local homomorphism preserves adic continuity.** A local
homomorphism `f : A →+* B` carries the maximal ideal of `A` into that of `B`, so it is continuous
for the adic topologies. In particular the reduction of an adically continuous lift to the
residue field is adically continuous. -/
theorem IsAdicallyContinuous.map {ρ : G →* GL n A} (hρ : ρ.IsAdicallyContinuous)
    {B : Type*} [CommRing B] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    ((GeneralLinearGroup.map f).comp ρ).IsAdicallyContinuous := by
  let _ : TopologicalSpace A := (maximalIdeal A).adicTopology
  let _ : TopologicalSpace B := (maximalIdeal B).adicTopology
  have hf : Continuous f := (IsAdic.continuous_iff_exists_pos_pow_map_le rfl rfl).2
    ⟨1, one_pos, by simpa using map_maximalIdeal_le f⟩
  exact fun i j ↦ (hf.comp (hρ i j)).congr fun g ↦ by simp

/-- **Twisting by an adically continuous character preserves adic continuity.** -/
theorem IsAdicallyContinuous.scalarTwist {ρ : G →* GL n A} (hρ : ρ.IsAdicallyContinuous)
    {η : G →* Aˣ} (hη : Continuous[_, (maximalIdeal A).adicTopology] fun g ↦ (η g : A)) :
    (η.scalarTwist ρ).IsAdicallyContinuous := by
  let _ : TopologicalSpace A := (maximalIdeal A).adicTopology
  have : IsTopologicalRing A := (maximalIdeal A).nonarchimedean.toIsTopologicalRing
  exact fun i j ↦ continuous_scalarTwist_apply_apply η ρ hη (hρ i j)

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **Adic continuity through the finite-level reductions.** A representation of a topological
group is adically continuous exactly when, for every `m`, its reduction
`G → GL n (A ⧸ 𝔪 ^ m)` has an open kernel; that is, when every reduction is continuous for the
discrete topology. -/
theorem isAdicallyContinuous_iff_forall_isOpen_ker {ρ : G →* GL n A} :
    ρ.IsAdicallyContinuous ↔ ∀ m : ℕ,
      IsOpen (((GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal A ^ m))).comp ρ).ker :
        Set G) := by
  rw [isAdicallyContinuous_iff, GeneralLinearGroup.forall_continuous_adicTopology_apply_iff]
  refine ⟨fun h m ↦ ?_, fun h m ↦
    ((GeneralLinearGroup.map _).comp ρ).isLocallyConstant_of_isOpen_ker (h (m + 1))⟩
  -- The kernel modulo `𝔪 ^ (m + 1)` is open, and it lies in the kernel modulo `𝔪 ^ m`.
  refine Subgroup.isOpen_mono (H₁ := ((GeneralLinearGroup.map
    (Ideal.Quotient.mk (maximalIdeal A ^ (m + 1)))).comp ρ).ker) ?_ ?_
  · simp only [← comap_ker]
    exact Subgroup.comap_mono
      (GeneralLinearGroup.ker_map_quotientMk_mono (Ideal.pow_le_pow_right m.le_succ))
  · convert (h m).isOpen_fiber 1 using 1
    ext g
    simp [mem_ker]

/-- **A representation with open kernel is adically continuous**, over any local ring: each of its
reductions has a kernel containing the open kernel of `ρ`. -/
theorem isAdicallyContinuous_of_isOpen_ker {ρ : G →* GL n A} (hρ : IsOpen (ρ.ker : Set G)) :
    ρ.IsAdicallyContinuous :=
  isAdicallyContinuous_iff_forall_isOpen_ker.2 fun _ ↦ isOpen_ker_comp_left hρ _

/-- **Adic continuity over a nilpotent maximal ideal.** When the maximal ideal is nilpotent, the
adic topology is discrete, and a representation is adically continuous exactly when its kernel is
open. -/
theorem isAdicallyContinuous_iff_isOpen_ker_of_isNilpotent (hA : IsNilpotent (maximalIdeal A))
    {ρ : G →* GL n A} : ρ.IsAdicallyContinuous ↔ IsOpen (ρ.ker : Set G) := by
  refine ⟨fun h ↦ ?_, isAdicallyContinuous_of_isOpen_ker⟩
  obtain ⟨m, hm⟩ := hA
  -- Reduction modulo `𝔪 ^ m = 0` is injective, so its kernel is the kernel of `ρ`.
  have hker :
      (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk (maximalIdeal A ^ m))).ker = ⊥ := by
    ext g
    rw [GeneralLinearGroup.mem_ker_map_quotientMk_iff, hm, Subgroup.mem_bot,
      GeneralLinearGroup.ext_iff]
    simp [sub_eq_zero]
  simpa [← comap_ker, hker] using isAdicallyContinuous_iff_forall_isOpen_ker.1 h m

/-- **Adic continuity over an Artinian local ring**, in particular over a field: a representation
is adically continuous exactly when its kernel is open, that is, when it is continuous for the
discrete topology on the coefficients. -/
theorem isAdicallyContinuous_iff_isOpen_ker [IsArtinianRing A] {ρ : G →* GL n A} :
    ρ.IsAdicallyContinuous ↔ IsOpen (ρ.ker : Set G) := by
  refine isAdicallyContinuous_iff_isOpen_ker_of_isNilpotent ?_
  simpa [ringJacobson_eq_maximalIdeal] using IsArtinianRing.isNilpotent_jacobson A

end Group

/-- **The unipotent representation of an adic local ring** `x ↦ !![1, x; 0, 1]` of the additive
group of `A` is adically continuous when `A` carries its maximal-ideal-adic topology, as `ℤ_p`
does (`TauCeti.Huber.PadicInt.isAdic_maximalIdeal`). -/
theorem isAdicallyContinuous_upperRightHom [TopologicalSpace A] (hA : IsAdic (maximalIdeal A)) :
    (GeneralLinearGroup.upperRightHom (R := A)).toMonoidHom.IsAdicallyContinuous := by
  rw [isAdicallyContinuous_iff_forall_continuous_apply hA]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.upperRightHom, continuous_const, continuous_toAdd]

/-- **Adic continuity over an Artinian local ring is discrete continuity.** The unipotent
representation `x ↦ !![1, x; 0, 1]` of the additive group of a topological Artinian local ring
`k`, in particular of a topological field, is adically continuous exactly when `k` is discrete.
So over a non-discrete field such as `ℚ_p` it is not adically continuous, although its entries
depend continuously on `x` in the topology of the field. -/
theorem isAdicallyContinuous_upperRightHom_iff_discreteTopology {k : Type*} [CommRing k]
    [IsLocalRing k] [IsArtinianRing k] [TopologicalSpace k] [SeparatelyContinuousAdd k] :
    (GeneralLinearGroup.upperRightHom (R := k)).toMonoidHom.IsAdicallyContinuous ↔
      DiscreteTopology k := by
  have hinj : Function.Injective (GeneralLinearGroup.upperRightHom (R := k)).toMonoidHom :=
    fun a b h ↦ Multiplicative.toAdd.injective (GeneralLinearGroup.injective_upperRightHom h)
  rw [isAdicallyContinuous_iff_isOpen_ker, (MonoidHom.ker_eq_bot_iff _).2 hinj, Subgroup.coe_bot,
    ← discreteTopology_iff_isOpen_singleton_one]
  exact (Homeomorph.ofAdd (X := k)).discreteTopology_iff.symm

end MonoidHom
