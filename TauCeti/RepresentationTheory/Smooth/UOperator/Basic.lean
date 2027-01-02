/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.Algebra.Module.NatInt
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The operators `U_t = e_C ∘ ρ(t)` at a compact subgroup

Let `ρ` be a smooth representation of a group `G` on a module `V` over a commutative ring `A`,
where `G` carries a topology for which multiplication is separately continuous, and let `C` be a
compact subgroup of `G` whose pro-order is invertible in `A`, so that the averaging projector
`e_C` onto the invariants `V^C` is defined (`Representation.smoothAverage`). For `t ∈ G` the
operator `U_t = e_C ∘ ρ(t)` (`Representation.uOperator`) maps `V` into `V^C`. On `V^C` it depends
only on the double coset `C t C`, and it is `ρ(t)` when `t⁻¹ C t ⊆ C`. When `C ∩ t C t⁻¹` is open
in `C` (for instance when `C` is open), `U_t` is the average of the translates `ρ(q t)` over
representatives `q` of `C ⧸ (C ∩ t C t⁻¹)`. The double coset operator `[C t C]` is their sum
(`Representation.doubleCosetOperator_apply_eq_finsum`), and so
`[C t C] = [C : C ∩ t C t⁻¹] • U_t` on `V^C`, the index being the number of cosets `h C` in
`C t C`.

The operators `U_t` are not multiplicative in general. They are when `C` splits along `t` and `t'`:
if every `c ∈ C` factors as `c = a * b` with `t a t⁻¹ ∈ C` and `t'⁻¹ b t' ∈ C`, then
`U_t ∘ U_{t'} = U_{t t'}` on `V^C` (`Representation.uOperator_uOperator_apply`). The reason is
that `U_t` is constant on the `C`-orbit of `ρ(t') v`, since the `b` fix `ρ(t') v` and `ρ(t)`
conjugates the `a` into `C`, so it does not see the average `U_{t'} v` of that orbit
(`Representation.map_smoothAverage_of_forall_apply_eq`). For the pro-`p` Iwahori
subgroup `C = I₁` of `GL_N` over a nonarchimedean local field and dominant diagonal `t`, `t'`, the
Iwahori factorisation of `I₁` into upper and lower triangular factors gives such splittings, and
`t ↦ U_t` is then a homomorphism from the dominant diagonal monoid to the endomorphisms of
`V^{I₁}`; `Representation.uOperatorHom` packages this for any submonoid all of whose pairs split
`C`.

## Main definitions

* `Representation.uOperator ρ C hC t`: the operator `U_t = e_C ∘ ρ(t)` on `V`.
* `Representation.invariantsUOperator ρ C hC t`: its restriction to `V^C`.
* `Representation.uOperatorHom ρ C hC T hT`: `t ↦ U_t` as a monoid homomorphism from a submonoid
  `T` of `G` to the endomorphisms of `V^C`, when every pair of elements of `T` splits `C`.

## Main results

* `Representation.uOperator_uOperator_apply`, `Representation.invariantsUOperator_mul`:
  `U_t (U_{t'} v) = U_{t t'} v` for `v ∈ V^C`, when `C` splits along `t` and `t'`.
* `Representation.invariantsUOperator_pow_mul`, `Representation.invariantsUOperator_pow`:
  `U_{t ^ k g} = U_t ^ k ∘ U_g` on `V^C`, when `C` splits along `t` and `t ^ j g` for every `j`, and
  the case `g = 1`.
* `Representation.uOperator_mul_mul_apply_of_mem`, `Representation.uOperator_apply_of_forall_mem`,
  `Representation.uOperator_smoothAverage_apply`: on `V^C`, `U_t` depends only on `C t C`,
  `U_t v = ρ(t) v` when `t⁻¹ C t ⊆ C`, and `U_t (e_C v) = U_t v` when `t C t⁻¹ ⊆ C`.
* `Representation.commute_uOperator`: an endomorphism commuting with the action commutes with
  every `U_t`.
* `Representation.uOperator_apply_eq_inverse_relIndex_smul_finsum`: for `C ∩ t C t⁻¹` open in
  `C`, `U_t` on `V^C` as the average of the translates `ρ(q t)`, `q ∈ C ⧸ (C ∩ t C t⁻¹)`.
* `Representation.doubleCosetOperator_apply_eq_relIndex_smul_uOperator`: for `C ∩ t C t⁻¹` open
  in `C`, `[C t C] = [C : C ∩ t C t⁻¹] • U_t` on `V^C`.
* `Representation.doubleCosetOperator_apply_eq_relIndex_smul_uOperator_of_subset_mul`: for
  `C ≤ K ⊆ C (t K t⁻¹)`, `[K t K] = [K : K ∩ t K t⁻¹] • U_t` on `V^K`.
* `Representation.uOperator_mul_left_apply_of_mem_normalizer`: `U_{n g} = ρ(n) ∘ U_g` when `n`
  normalizes `C`.
* `Representation.relIndex_smul_smoothAverage_add_uOperator`: for `L = C ∪ C s C`, the relation
  `[L : C] • e_L v + U_s v = v + [L : C] • U_s v` on `V^C`.
* `Representation.apply_uOperator_of_forall_exists_conj_mem`,
  `Representation.apply_doubleCosetOperator_of_forall_exists_conj_mem`: for compact subgroups
  `C ≤ P` of invertible pro-order, `U_t` and `[C t C]` preserve `C`-fixed `P`-eigenvectors under a
  left-`C` clearing condition.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* T. J. Haines, R. E. Kottwitz and A. Prasad, *Iwahori–Hecke algebras*, J. Ramanujan Math. Soc.
  25 (2010), §1.

The formal proof of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC) proves the cases of the pro-`p` Iwahori subgroup of `GL_N` in
`src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` (`New.compactMean_diagGL_compactMean_diagGL`,
`New.iwahoriHeckeHom`) and `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean`
(`New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`); the general statements on splittings and
double cosets above, for any compact subgroup and any splitting, were written independently of its
code. `Representation.apply_uOperator_of_forall_exists_conj_mem` and
`Representation.apply_doubleCosetOperator_of_forall_exists_conj_mem` are adapted from
`New.Patching.parahoricEigenspace_mem_invtSubmodule` in
`src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean.
-/

public section

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)

/-! ### The operators `U_t` -/

/-- **The operator `U_t = e_C ∘ ρ(t)`**: translate by `t`, then average over the compact subgroup
`C`. It maps `V` into the invariants `V^C` (`Representation.uOperator_apply_mem_invariants`). -/
noncomputable def uOperator (t : G) : V →ₗ[A] V :=
  smoothAverage (ρ.comp C.subtype) hC ∘ₗ ρ t

/-- The defining formula `U_t v = e_C (ρ(t) v)`. -/
theorem uOperator_apply (t : G) (v : V) :
    ρ.uOperator C hC t v = smoothAverage (ρ.comp C.subtype) hC (ρ t v) :=
  (rfl)

variable {ρ C hC} in
/-- An endomorphism commuting with the action commutes with the operators `U_t`. -/
theorem commute_uOperator {f : Module.End A V} (hf : ∀ g, Commute f (ρ g)) (t : G) :
    Commute f (ρ.uOperator C hC t) := by
  have h : ρ.uOperator C hC t = smoothAverage (ρ.comp C.subtype) hC * ρ t :=
    LinearMap.ext fun v ↦ by rw [uOperator_apply, mul_apply_eq_comp]
  exact h ▸ (commute_smoothAverage (ρ.comp C.subtype) hC fun c ↦ hf c).mul_right (hf t)

/-- The operator `U_t` takes values in the invariants `V^C`. -/
theorem uOperator_apply_mem_invariants (t : G) (v : V) :
    ρ.uOperator C hC t v ∈ invariants (ρ.comp C.subtype) :=
  smoothAverage_apply_mem_invariants _ hC _

/-- `U_t` does not change when `t` is multiplied on the left by an element of `C`. -/
theorem uOperator_mul_left_of_mem {c : G} (hc : c ∈ C) (t : G) :
    ρ.uOperator C hC (c * t) = ρ.uOperator C hC t := by
  ext v
  -- `ρ(c t) v = ρ(c) (ρ(t) v)` with `c ∈ C`, which `e_C` does not see.
  have h : ρ (c * t) v = (ρ.comp C.subtype) ⟨c, hc⟩ (ρ t v) := by
    simp [← mul_apply_eq_comp, ← map_mul]
  rw [uOperator_apply, uOperator_apply, h, smoothAverage_apply_apply]

/-- Right translation of the index: `U_{t g} v = U_t (ρ(g) v)`. -/
theorem uOperator_mul_right_apply (t g : G) (v : V) :
    ρ.uOperator C hC (t * g) v = ρ.uOperator C hC t (ρ g v) := by
  rw [uOperator_apply, uOperator_apply, map_mul, mul_apply_eq_comp]

/-- On `V^C`, `U_t` does not change when `t` is multiplied on the right by an element of `C`. -/
theorem uOperator_mul_right_apply_of_mem {c : G} (hc : c ∈ C) (t : G) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    ρ.uOperator C hC (t * c) v = ρ.uOperator C hC t v := by
  rw [uOperator_mul_right_apply]
  congr 1
  simpa using (mem_invariants _ v).1 hv ⟨c, hc⟩

/-- On `V^C`, `U_t` depends only on the double coset `C t C`. -/
theorem uOperator_mul_mul_apply_of_mem {c c' : G} (hc : c ∈ C) (hc' : c' ∈ C) (t : G) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    ρ.uOperator C hC (c * t * c') v = ρ.uOperator C hC t v := by
  rw [uOperator_mul_right_apply_of_mem ρ C hC hc' _ hv, uOperator_mul_left_of_mem ρ C hC hc]

/-- If `t⁻¹ C t ⊆ C` (for instance if `t` normalises `C`), then `U_t` is `ρ(t)` on `V^C`: the
average can be dropped. -/
theorem uOperator_apply_of_forall_mem {t : G} (ht : ∀ c ∈ C, t⁻¹ * c * t ∈ C) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) : ρ.uOperator C hC t v = ρ t v := by
  have hle : C ≤ C.map (MulAut.conj t) := fun c hc ↦ by
    rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    exact ht c hc
  have hmem : ρ t v ∈ invariants (ρ.comp (C.map (MulAut.conj t)).subtype) := by
    simpa only [invariantsConjLinearEquiv_apply] using
      (ρ.invariantsConjLinearEquiv C t ⟨v, hv⟩).property
  exact smoothAverage_apply_of_mem_invariants _ hC (invariants_comp_subtype_antitone hle hmem)

/-- If `t C t⁻¹ ⊆ C` (for instance if `t` normalizes `C`), then `U_t (e_C v) = U_t v` for every
`v : V`. -/
theorem uOperator_smoothAverage_apply {t : G} (ht : ∀ c ∈ C, t * c * t⁻¹ ∈ C) (v : V) :
    ρ.uOperator C hC t (smoothAverage (σ := ρ.comp C.subtype) hC v) = ρ.uOperator C hC t v := by
  refine map_smoothAverage_of_forall_apply_eq (ρ.comp C.subtype) hC (ρ.uOperator C hC t) fun c ↦ ?_
  have h : ρ t ((ρ.comp C.subtype) c v) =
      (ρ.comp C.subtype) ⟨t * c.val * t⁻¹, ht c.val c.prop⟩ (ρ t v) := by
    simp [← mul_apply_eq_comp, ← map_mul]
  rw [uOperator_apply, uOperator_apply, h, smoothAverage_apply_apply]

/-- `U_{n g} = ρ(n) ∘ U_g` when `n` normalizes `C`. -/
theorem uOperator_mul_left_apply_of_mem_normalizer {n : G}
    (hn : n ∈ Subgroup.normalizer (C : Set G)) (g : G) (v : V) :
    ρ.uOperator C hC (n * g) v = ρ n (ρ.uOperator C hC g v) := by
  rw [uOperator_apply, uOperator_apply, map_mul, mul_apply_eq_comp,
    smoothAverage_apply_comm_of_mem_normalizer ρ C hC hn]

/-- On `V^C`, `U_c` is the identity for every `c ∈ C`. -/
theorem uOperator_apply_of_mem {c : G} (hc : c ∈ C) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) : ρ.uOperator C hC c v = v := by
  rw [uOperator_apply_of_forall_mem ρ C hC (fun c' hc' ↦ by
    exact C.mul_mem (C.mul_mem (C.inv_mem hc) hc') hc) hv]
  simpa using (mem_invariants _ v).1 hv ⟨c, hc⟩

/-- On `V^C`, `U_1` is the identity. -/
theorem uOperator_one_apply {v : V} (hv : v ∈ invariants (ρ.comp C.subtype)) :
    ρ.uOperator C hC 1 v = v :=
  uOperator_apply_of_mem ρ C hC C.one_mem hv

/-- **Multiplicativity of the operators `U_t`.** Suppose that every `c ∈ C` factors as `c = a * b`
with `t a t⁻¹ ∈ C` and `t'⁻¹ b t' ∈ C`. Then `U_t (U_{t'} v) = U_{t t'} v` for every
`v ∈ V^C`. -/
theorem uOperator_uOperator_apply {t t' : G}
    (h : ∀ c ∈ C, ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ t'⁻¹ * b * t' ∈ C) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    ρ.uOperator C hC t (ρ.uOperator C hC t' v) = ρ.uOperator C hC (t * t') v := by
  rw [uOperator_apply ρ C hC t', uOperator_apply ρ C hC t,
    map_apply_smoothAverage_of_factor ρ C hC (smoothAverage (ρ.comp C.subtype) hC)
      (fun c hc w ↦ smoothAverage_apply_apply (ρ.comp C.subtype) hC ⟨c, hc⟩ w) (v := ρ t' v)
      fun c hc ↦ by
        obtain ⟨a, b, hcab, ha, hb⟩ := h c hc
        refine ⟨a, b, hcab, ha, ?_⟩
        apply mem_stabilizer.1
        rw [stabilizer_conj, ← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv,
          MulAut.conj_symm_apply]
        exact mem_invariants_comp_subtype_iff.1 hv hb,
    uOperator_apply, map_mul, mul_apply_eq_comp]

/-! ### The operators `U_t` on the invariants -/

/-- The operator `U_t` restricted to the invariants `V^C`. -/
noncomputable def invariantsUOperator (t : G) : Module.End A (invariants (ρ.comp C.subtype)) :=
  (ρ.uOperator C hC t).restrict fun v _ ↦ ρ.uOperator_apply_mem_invariants C hC t v

@[simp]
theorem coe_invariantsUOperator_apply (t : G) (v : invariants (ρ.comp C.subtype)) :
    (ρ.invariantsUOperator C hC t v : V) = ρ.uOperator C hC t v :=
  (rfl)

/-- On `V^C`, `U_1` is the identity. -/
@[simp]
theorem invariantsUOperator_one : ρ.invariantsUOperator C hC 1 = 1 := by
  ext v
  exact ρ.uOperator_one_apply C hC v.property

/-- If `z` acts on `V^C` by the scalar `a`, then `U_{t z} = a • U_t` on `V^C`. -/
theorem invariantsUOperator_mul_right_of_forall_apply_eq_smul {z : G} {a : A}
    (ha : ∀ v ∈ invariants (ρ.comp C.subtype), ρ z v = a • v) (t : G) :
    ρ.invariantsUOperator C hC (t * z) = a • ρ.invariantsUOperator C hC t := by
  ext v
  simp [uOperator_mul_right_apply, ha v v.property]

/-- **Multiplicativity of the operators `U_t` on `V^C`.** If every `c ∈ C` factors as `c = a * b`
with `t a t⁻¹ ∈ C` and `t'⁻¹ b t' ∈ C`, then `U_{t t'} = U_t ∘ U_{t'}` on `V^C`. -/
theorem invariantsUOperator_mul {t t' : G}
    (h : ∀ c ∈ C, ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ t'⁻¹ * b * t' ∈ C) :
    ρ.invariantsUOperator C hC (t * t') =
      ρ.invariantsUOperator C hC t * ρ.invariantsUOperator C hC t' := by
  ext v
  exact (ρ.uOperator_uOperator_apply C hC h v.property).symm

/-- **Multiplication by a power.** Suppose that `C` splits along `t` and `tᵏ g` for every `k`: every
`c ∈ C` factors as `c = a * b` with `t a t⁻¹ ∈ C` and `(tᵏ g)⁻¹ b (tᵏ g) ∈ C`, where `a` and `b` may
depend on `k`. Then `U_{tᵏ g} = U_t ^ k ∘ U_g` on `V^C`. -/
theorem invariantsUOperator_pow_mul {t g : G}
    (h : ∀ k : ℕ, ∀ c ∈ C,
      ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ (t ^ k * g)⁻¹ * b * (t ^ k * g) ∈ C)
    (k : ℕ) : ρ.invariantsUOperator C hC (t ^ k * g) =
      ρ.invariantsUOperator C hC t ^ k * ρ.invariantsUOperator C hC g := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ k ih => rw [pow_succ', mul_assoc, invariantsUOperator_mul _ _ _ (h k), ih, pow_succ',
      mul_assoc]

/-- **Powers of `U_t`.** Suppose that for every `k` every `c ∈ C` factors as `c = a * b` with
`t a t⁻¹ ∈ C` and `t⁻ᵏ b tᵏ ∈ C`. Then the `k`-th power of `U_t` on `V^C` is the operator of
`tᵏ`. -/
theorem invariantsUOperator_pow {t : G}
    (h : ∀ k : ℕ, ∀ c ∈ C, ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ (t ^ k)⁻¹ * b * t ^ k ∈ C)
    (k : ℕ) : ρ.invariantsUOperator C hC t ^ k = ρ.invariantsUOperator C hC (t ^ k) := by
  simpa using (ρ.invariantsUOperator_pow_mul C hC (g := 1) (by simpa using h) k).symm

/-- **The operators `U_t` as a monoid homomorphism.** For a submonoid `T` of `G` such that every
pair `t, t' ∈ T` splits `C` (every `c ∈ C` is `a * b` with `t a t⁻¹ ∈ C` and
`t'⁻¹ b t' ∈ C`), `t ↦ U_t` is a monoid homomorphism from `T` to the endomorphisms of `V^C`. -/
noncomputable def uOperatorHom (T : Submonoid G)
    (hT : ∀ t ∈ T, ∀ t' ∈ T, ∀ c ∈ C,
      ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ t'⁻¹ * b * t' ∈ C) :
    T →* Module.End A (invariants (ρ.comp C.subtype)) where
  toFun t := ρ.invariantsUOperator C hC t
  map_one' := ρ.invariantsUOperator_one C hC
  map_mul' t t' := ρ.invariantsUOperator_mul C hC (hT t t.property t' t'.property)

@[simp]
theorem uOperatorHom_apply (T : Submonoid G)
    (hT : ∀ t ∈ T, ∀ t' ∈ T, ∀ c ∈ C,
      ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ t'⁻¹ * b * t' ∈ C) (t : T) :
    ρ.uOperatorHom C hC T hT t = ρ.invariantsUOperator C hC t :=
  (rfl)

/-! ### The double coset operator -/

section DoubleCoset

open Pointwise

/-- On `V^C`, the operator `U_t` is the average of the translates `ρ(q t) v` over representatives
`q` of `C ⧸ (C ∩ t C t⁻¹)`, when `C ∩ t C t⁻¹` is open in `C` (for instance when `C` is open,
by `Subgroup.isOpen_conjAct_smul_subgroupOf`). -/
theorem uOperator_apply_eq_inverse_relIndex_smul_finsum {t : G}
    (hopen : IsOpen (((ConjAct.toConjAct t • C).subgroupOf C : Subgroup C) : Set C)) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    ρ.uOperator C hC t v = Ring.inverse ((ConjAct.toConjAct t • C).relIndex C : A) •
      ∑ᶠ q : C ⧸ (ConjAct.toConjAct t • C).subgroupOf C, ρ ((q.out : G) * t) v := by
  -- `C ∩ t C t⁻¹` fixes `ρ(t) v`, since `t⁻¹ c t ∈ C` for its elements `c`.
  have hstab : (ConjAct.toConjAct t • C).subgroupOf C ≤ stabilizer (ρ.comp C.subtype) (ρ t v) :=
    fun c hc ↦ by
      rw [mem_stabilizer, MonoidHom.comp_apply, Subgroup.coe_subtype]
      apply mem_stabilizer.1
      rw [stabilizer_conj, ← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv,
        MulAut.conj_symm_apply]
      exact mem_invariants_comp_subtype_iff.1 hv
        (Subgroup.mem_conjAct_smul_iff.1 (Subgroup.mem_subgroupOf.1 hc))
  rw [uOperator_apply, smoothAverage_apply_of_le _ hC hopen hstab, Subgroup.relIndex]
  simp [← mul_apply_eq_comp, ← map_mul]

/-- **The double coset operator and `U_t`.** For a compact subgroup `C` with `C ∩ t C t⁻¹` open in
`C` (for instance `C` compact open, by `Subgroup.isOpen_conjAct_smul_subgroupOf`) and `v ∈ V^C`,
the double coset operator `[C t C] v = ∑_{h C ⊆ C t C} ρ(h) v` is `[C : C ∩ t C t⁻¹]` times
`U_t v`; the index is the number of cosets `h C` in `C t C`. -/
theorem doubleCosetOperator_apply_eq_relIndex_smul_uOperator {t : G}
    (hopen : IsOpen (((ConjAct.toConjAct t • C).subgroupOf C : Subgroup C) : Set C)) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    ρ.doubleCosetOperator C t v = (ConjAct.toConjAct t • C).relIndex C • ρ.uOperator C hC t v := by
  have hu : IsUnit ((ConjAct.toConjAct t • C).relIndex C : A) := hC.isUnit_index hopen
  rw [uOperator_apply_eq_inverse_relIndex_smul_finsum ρ C hC hopen hv, smul_comm,
    Ring.inverse_natCast_smul_nsmul hu,
    doubleCosetOperator_apply_eq_finsum t (by rwa [weightSpace_one])]

/-- For `C ∩ t C t⁻¹` open in `C`, the double coset operator `[C t C]` on `V^C` is
`[C : C ∩ t C t⁻¹]` times the operator `U_t`. -/
theorem invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator {t : G}
    (hopen : IsOpen (((ConjAct.toConjAct t • C).subgroupOf C : Subgroup C) : Set C)) :
    ρ.invariantsDoubleCosetOperator C t =
      ((ConjAct.toConjAct t • C).relIndex C : A) • ρ.invariantsUOperator C hC t := by
  ext v
  rw [coe_invariantsDoubleCosetOperator_apply,
    doubleCosetOperator_apply_eq_relIndex_smul_uOperator ρ C hC hopen v.property]
  simp [Nat.cast_smul_eq_nsmul]

/-- **Double coset operators of a larger subgroup.** Let `K` be a subgroup that contains the compact
subgroup `C` and lies in `C (t K t⁻¹)`. On `V^K`, the double coset operator `[K t K]` is
`[K : K ∩ t K t⁻¹]` times the operator `U_t = e_C ∘ ρ(t)`, since the elements of `C` represent all
the cosets of `K` in `K t K`. Only the pro-order of `C` has to be invertible. -/
theorem doubleCosetOperator_apply_eq_relIndex_smul_uOperator_of_subset_mul {K : Subgroup G} {t : G}
    (hCK : C ≤ K) (h : (K : Set G) ⊆ C * (ConjAct.toConjAct t • K : Subgroup G)) {v : V}
    (hv : v ∈ invariants (ρ.comp K.subtype)) :
    ρ.doubleCosetOperator K t v = (ConjAct.toConjAct t • K).relIndex K • ρ.uOperator C hC t v := by
  have hv' : v ∈ weightSpace (ρ.comp K.subtype) 1 := by rwa [weightSpace_one]
  have hT : ρ.doubleCosetOperator K t v ∈ invariants (ρ.comp C.subtype) :=
    invariants_comp_subtype_antitone hCK <| by
      simpa only [weightSpace_one] using doubleCosetOperator_apply_mem_weightSpace t hv'
  rw [uOperator_apply, ← smoothAverage_apply_of_mem_invariants _ hC hT]
  refine ρ.map_doubleCosetOperator_apply (smoothAverage (ρ.comp C.subtype) hC : V →+ V)
    (fun k hk ↦ ?_) hv'
  obtain ⟨c, hc, x, hx, rfl⟩ := h hk
  have hx' : ρ x (ρ t v) = ρ t v := by
    have := mem_invariants_comp_subtype_iff.1 hv (Subgroup.mem_conjAct_smul_iff.1 hx)
    rw [← mul_apply_eq_comp, ← map_mul, show x * t = t * (t⁻¹ * x * t) by group, map_mul,
      mul_apply_eq_comp, mem_stabilizer.1 this]
  simpa [hx'] using smoothAverage_apply_apply (ρ.comp C.subtype) hC ⟨c, hc⟩ (ρ t v)

end DoubleCoset

omit [SeparatelyContinuousMul G] [CompactSpace C] in
/-- If `L = C ∪ C s C`, then `C` is maximal in `L`, so the stabilizer in `L` of a vector `v ∈ V^C`
is `C`, which is then open in `L`, or `L`, and then `s` fixes `v` as well. -/
private theorem isOpen_subgroupOf_or_apply_eq {L : Subgroup G} {s : G}
    (hs : ∀ l ∈ L, l ∈ C ∨ l ∈ DoubleCoset.doubleCoset s (C : Set G) C) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    IsOpen (C.subgroupOf L : Set L) ∨ v ∈ invariants (ρ.comp L.subtype) ∧ ρ s v = v := by
  have hvC : ∀ c ∈ C, ρ c v = v := fun c hc ↦ hv ⟨c, hc⟩
  by_cases hfixed : ∃ l ∈ L, l ∉ C ∧ ρ l v = v
  · obtain ⟨l, hl, hlC, hlv⟩ := hfixed
    have hsv : ρ s v = v := by
      obtain ⟨c, hc, c', hc', rfl⟩ := DoubleCoset.mem_doubleCoset.1 ((hs l hl).resolve_left hlC)
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hvC c' hc'] at hlv
      exact (ρ.apply_bijective c).injective (hlv.trans (hvC c hc).symm)
    refine .inr ⟨fun ⟨x, hx⟩ ↦ ?_, hsv⟩
    rcases hs x hx with h | h
    · exact hvC x h
    · obtain ⟨c, hc, c', hc', rfl⟩ := DoubleCoset.mem_doubleCoset.1 h
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, map_mul, mul_apply_eq_comp,
        mul_apply_eq_comp, hvC c' hc', hsv, hvC c hc]
  · have h : C.subgroupOf L = stabilizer (ρ.comp L.subtype) v := Subgroup.ext fun l ↦
      ⟨fun hl ↦ mem_stabilizer.2 (hvC l hl), fun hl ↦ by_contra fun h ↦
        hfixed ⟨l, l.property, h, mem_stabilizer.1 hl⟩⟩
    exact .inl (h ▸ IsSmooth.isOpen_stabilizer v)

/-- **The averaging projector of a larger compact group with two double cosets.** Let `C ≤ L` be
compact subgroups of invertible pro-order, with `L = C ∪ C s C`. On `V^C`, the projector `e_L`
and the operator `U_s` determine each other when the indices `[L : C]` and `[L : C] - 1` are
invertible: `[L : C] • e_L v + U_s v = v + [L : C] • U_s v`. -/
theorem relIndex_smul_smoothAverage_add_uOperator {L : Subgroup G} [CompactSpace L]
    (hL : TauCeti.HasUnitProOrder A L) (hCL : C ≤ L)
    {s : G} (hs : ∀ l ∈ L, l ∈ C ∨ l ∈ DoubleCoset.doubleCoset s (C : Set G) C) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    C.relIndex L • smoothAverage (ρ.comp L.subtype) hL v + ρ.uOperator C hC s v =
      v + C.relIndex L • ρ.uOperator C hC s v := by
  classical
  rcases isOpen_subgroupOf_or_apply_eq ρ C hs hv with hopen | ⟨hvL, hsv⟩
  swap
  · rw [smoothAverage_apply_of_mem_invariants _ hL hvL, uOperator_apply, hsv,
      smoothAverage_apply_of_mem_invariants _ hC hv, add_comm]
  have := (C.subgroupOf L).quotient_finite_of_isOpen hopen
  have := Fintype.ofFinite (L ⧸ C.subgroupOf L)
  have hstab : C.subgroupOf L ≤ stabilizer (ρ.comp L.subtype) v := fun c hc ↦
    mem_stabilizer.2 (hv ⟨c, hc⟩)
  -- `e_C` fixes the average over `L`, and sends each translate `ρ(l) v` to `v` or to `U_s v`.
  have hq (q : L ⧸ C.subgroupOf L) : ρ.uOperator C hC (q.out : G) v =
      ρ.uOperator C hC s v +
        if q = ((1 : L) : L ⧸ C.subgroupOf L) then v - ρ.uOperator C hC s v else 0 := by
    split_ifs with h
    · have h1 : (q.out : G) ∈ C := by
        rw [← q.out_eq, QuotientGroup.eq, mul_one, inv_mem_iff] at h
        exact h
      rw [uOperator_apply_of_mem ρ C hC h1 hv, add_sub_cancel]
    · have h1 : (q.out : G) ∉ C := fun h1 ↦ h <| by
        rw [← q.out_eq, QuotientGroup.eq, mul_one, inv_mem_iff]
        exact h1
      obtain ⟨c, hc, c', hc', h2⟩ := DoubleCoset.mem_doubleCoset.1
        ((hs _ q.out.property).resolve_left h1)
      rw [h2, uOperator_mul_mul_apply_of_mem ρ C hC hc hc' _ hv, add_zero]
  have hfix : smoothAverage (ρ.comp C.subtype) hC (smoothAverage (ρ.comp L.subtype) hL v) =
      smoothAverage (ρ.comp L.subtype) hL v :=
    smoothAverage_apply_of_mem_invariants _ hC
      (invariants_comp_subtype_antitone hCL (smoothAverage_apply_mem_invariants _ hL v))
  have hsum : C.relIndex L • smoothAverage (ρ.comp L.subtype) hL v =
      ∑ q : L ⧸ C.subgroupOf L, ρ.uOperator C hC (q.out : G) v := by
    rw [← hfix, smoothAverage_apply_of_le _ hL hopen hstab, map_smul, Subgroup.relIndex,
      smul_comm, Ring.inverse_natCast_smul_nsmul (hL.isUnit_index hopen), finsum_eq_sum_of_fintype,
      map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (ρ.uOperator_apply C hC _ v).symm
  rw [hsum, Finset.sum_congr rfl fun q _ ↦ hq q, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _), Finset.card_univ,
    Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  abel

/-- Every `U`-operator `ρ.uOperator C hC t` preserves every subrepresentation `W`.
Adapted from grh-lean (`src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`,
`New.compactMean_mem_cyclicSpan`, Apache 2.0, Copyright 2026 Anthropic PBC). -/
theorem uOperator_apply_mem_subrepresentation (W : Subrepresentation ρ) (t : G) {v : V}
    (hv : v ∈ W) :
    ρ.uOperator C hC t v ∈ W := by
  rw [uOperator_apply]
  exact smoothAverage_apply_mem (ρ.comp C.subtype) hC (W.res C.subtype)
    (W.apply_mem_toSubmodule t hv)

/-- The `U`-operator `invariantsUOperator C hC t` preserves the `C`-invariants
`W.toSubmodule.submoduleOf V^C` of every subrepresentation `W`. -/
theorem invariantsUOperator_apply_mem_submoduleOf (W : Subrepresentation ρ) (t : G)
    {v : invariants (ρ.comp C.subtype)}
    (hv : v ∈ W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype))) :
    ρ.invariantsUOperator C hC t v ∈ W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)) := by
  rw [Submodule.submoduleOf, Submodule.mem_comap] at hv ⊢
  simpa [coe_invariantsUOperator_apply] using ρ.uOperator_apply_mem_subrepresentation C hC W t hv

section Eigenspace

open scoped Pointwise

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ] [CompactSpace C] in
private theorem apply_apply_eq_apply_mul (a b : G) (v : V) : ρ a (ρ b v) = ρ (a * b) v := by
  rw [← mul_apply_eq_comp, ← map_mul]

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ] [CompactSpace C] in
private theorem apply_apply_eq_of_mem_invariants {P : Subgroup G} {c : G → A} {y : V}
    (hyC : y ∈ invariants (ρ.comp C.subtype)) (hyP : ∀ k ∈ P, ρ k y = c k • y)
    {u p : G} (hu : u ∈ C) (hp : p ∈ P) :
    ρ u (ρ p y) = ρ p y := by
  rw [hyP p hp, map_smul, mem_invariants_comp_subtype_iff.1 hyC hu]

private theorem uOperator_apply_mul_of_clear {P : Subgroup G} (hCP : C ≤ P)
    {t : G} {c : G → A} {y : V}
    (hyC : y ∈ invariants (ρ.comp C.subtype)) (hyP : ∀ k ∈ P, ρ k y = c k • y)
    (hclear : ∀ m ∈ P, ∃ u ∈ C, t⁻¹ * (u * m) * t ∈ P ∧ c (t⁻¹ * (u * m) * t) = c (u * m))
    {p g : G} (hp : p ∈ P) (hgP : g ∈ P) (hgy : ρ g y = y) :
    smoothAverage (ρ.comp C.subtype) hC (ρ p (ρ g (ρ t y))) = ρ.uOperator C hC t (ρ p y) := by
  obtain ⟨u, hu, hconj_mem, hc_eq⟩ := hclear (p * g) (P.mul_mem hp hgP)
  have hmove : ρ (u * (p * g)) (ρ t y) = ρ t (ρ (u * (p * g)) y) := by
    have hL : ρ (u * (p * g)) (ρ t y) = ρ t (ρ (t⁻¹ * (u * (p * g)) * t) y) := by
      rw [apply_apply_eq_apply_mul, apply_apply_eq_apply_mul]
      congr 2; group
    rw [hL, hyP _ hconj_mem, hc_eq, ← hyP _ (P.mul_mem (hCP hu) (P.mul_mem hp hgP))]
  have happly := smoothAverage_apply_apply (ρ.comp C.subtype) hC ⟨u, hu⟩ (ρ (p * g) (ρ t y))
  have hu_fix : ρ u (ρ p y) = ρ p y := apply_apply_eq_of_mem_invariants ρ C hyC hyP hu hp
  calc smoothAverage (ρ.comp C.subtype) hC (ρ p (ρ g (ρ t y)))
      = smoothAverage (ρ.comp C.subtype) hC (ρ u (ρ (p * g) (ρ t y))) := by
          simpa [map_mul, mul_apply_eq_comp] using happly.symm
    _ = smoothAverage (ρ.comp C.subtype) hC (ρ t (ρ (u * (p * g)) y)) := by
          rw [apply_apply_eq_apply_mul, hmove]
    _ = ρ.uOperator C hC t (ρ p y) := by
          simp [uOperator_apply, map_mul, mul_apply_eq_comp, hgy, hu_fix]

private theorem apply_smoothAverage_stabilizer_eq_uOperator {P : Subgroup G} (hCP : C ≤ P)
    {t : G} {c : G → A} {y : V}
    (hyC : y ∈ invariants (ρ.comp C.subtype)) (hyP : ∀ k ∈ P, ρ k y = c k • y)
    (hclear : ∀ m ∈ P, ∃ u ∈ C, t⁻¹ * (u * m) * t ∈ P ∧ c (t⁻¹ * (u * m) * t) = c (u * m))
    [CompactSpace ↥(P ⊓ ρ.stabilizer y)] (hS_pro : TauCeti.HasUnitProOrder A ↥(P ⊓ ρ.stabilizer y))
    {p : G} (hp : p ∈ P) :
    ρ p (smoothAverage (ρ.comp (P ⊓ ρ.stabilizer y).subtype) hS_pro (ρ t y)) =
      ρ.uOperator C hC t (ρ p y) := by
  let S : Subgroup G := P ⊓ ρ.stabilizer y
  have hCfix : ρ p (smoothAverage (ρ.comp S.subtype) hS_pro (ρ t y)) ∈
      invariants (ρ.comp C.subtype) := by
    rw [mem_invariants_comp_subtype_iff]
    intro u hu
    have hconj : p⁻¹ * u * p ∈ S :=
      Subgroup.mem_inf.mpr ⟨P.mul_mem (P.mul_mem (P.inv_mem hp) (hCP hu)) hp,
        mem_stabilizer.mpr <| by
          calc ρ (p⁻¹ * u * p) y
              = ρ p⁻¹ (ρ u (ρ p y)) := by simp [map_mul, mul_apply_eq_comp]
            _ = ρ p⁻¹ (ρ p y) := by rw [apply_apply_eq_of_mem_invariants ρ C hyC hyP hu hp]
            _ = y := inv_self_apply ρ p y⟩
    have hconj_apply (v : V) : ρ p (ρ (p⁻¹ * u * p) v) = ρ u (ρ p v) := by
      rw [apply_apply_eq_apply_mul, apply_apply_eq_apply_mul]
      congr 2; group
    have h1 := apply_smoothAverage_apply (ρ.comp S.subtype) hS_pro ⟨p⁻¹ * u * p, hconj⟩ (ρ t y)
    simpa only [mem_stabilizer, MonoidHom.comp_apply, Subgroup.coe_subtype, hconj_apply] using
      congrArg (ρ p) h1
  have hconst (g : S) :
      (smoothAverage (ρ.comp C.subtype) hC ∘ₗ ρ p) ((ρ.comp S.subtype) g (ρ t y)) =
        (smoothAverage (ρ.comp C.subtype) hC ∘ₗ ρ p) (ρ t y) := by
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [uOperator_apply_mul_of_clear ρ C hC hCP hyC hyP hclear hp g.property.1 g.property.2,
      ← uOperator_apply_mul_of_clear ρ C hC hCP hyC hyP hclear hp P.one_mem (by simp),
      map_one, one_apply_eq_self]
  calc ρ p (smoothAverage (ρ.comp S.subtype) hS_pro (ρ t y))
      = (smoothAverage (ρ.comp C.subtype) hC ∘ₗ ρ p)
          (smoothAverage (ρ.comp S.subtype) hS_pro (ρ t y)) :=
        (smoothAverage_apply_of_mem_invariants _ hC hCfix).symm
    _ = (smoothAverage (ρ.comp C.subtype) hC ∘ₗ ρ p) (ρ t y) :=
        map_smoothAverage_of_forall_apply_eq (ρ.comp S.subtype) hS_pro _ hconst
    _ = ρ.uOperator C hC t (ρ p y) := by
        simpa using uOperator_apply_mul_of_clear ρ C hC hCP hyC hyP hclear hp P.one_mem (by simp)

/-- **Invariance of `C`-fixed `P`-eigenvectors under `U_t`.** Let `C ≤ P` be compact subgroups of
invertible pro-order in `A`, and suppose every `m ∈ P` admits `u ∈ C` with `t⁻¹ * (u * m) * t ∈ P`
and `c (t⁻¹ * (u * m) * t) = c (u * m)`. If `y ∈ V^C` satisfies `ρ k y = c k • y` for all `k ∈ P`,
then `ρ.uOperator C hC t y` also satisfies `ρ k (ρ.uOperator C hC t y) = c k • ρ.uOperator C hC t y`
for all `k ∈ P`. -/
theorem apply_uOperator_of_forall_exists_conj_mem {P : Subgroup G} [CompactSpace P] (hCP : C ≤ P)
    (hP : TauCeti.HasUnitProOrder A P) {t : G} {c : G → A} {y : V}
    (hyC : y ∈ invariants (ρ.comp C.subtype)) (hyP : ∀ k ∈ P, ρ k y = c k • y)
    (hclear : ∀ m ∈ P, ∃ u ∈ C, t⁻¹ * (u * m) * t ∈ P ∧ c (t⁻¹ * (u * m) * t) = c (u * m))
    {k : G} (hk : k ∈ P) :
    ρ k (ρ.uOperator C hC t y) = c k • ρ.uOperator C hC t y := by
  let S : Subgroup G := P ⊓ ρ.stabilizer y
  have hS_open : IsOpen ((S.subgroupOf P : Subgroup P) : Set P) := by
    have hsub : S.subgroupOf P = (ρ.stabilizer y).subgroupOf P := by
      simp [S]
    rw [hsub]
    exact Subgroup.subgroupOf_isOpen P _ (IsSmooth.isOpen_stabilizer (ρ := ρ) y)
  have hS_compact : CompactSpace S :=
    Subgroup.compactSpace_of_le_of_isOpen_subgroupOf inf_le_left hS_open
  have hS_pro : TauCeti.HasUnitProOrder A S :=
    hP.of_le_of_isOpen_subgroupOf inf_le_left hS_open
  have havg : smoothAverage (ρ.comp S.subtype) hS_pro (ρ t y) = ρ.uOperator C hC t y := by
    simpa using
      apply_smoothAverage_stabilizer_eq_uOperator ρ C hC hCP hyC hyP hclear hS_pro P.one_mem
  rw [← havg, apply_smoothAverage_stabilizer_eq_uOperator ρ C hC hCP hyC hyP hclear hS_pro hk,
    hyP k hk, map_smul, havg]

include hC in
/-- **Invariance of `C`-fixed `P`-eigenvectors under the double coset operator `[C t C]`.**
Under the hypotheses of `apply_uOperator_of_forall_exists_conj_mem` together with `C ∩ t C t⁻¹`
being open in `C` (`hopen`), the double coset operator `ρ.doubleCosetOperator C t` preserves the
`C`-fixed vectors on which `P` acts by `k ↦ c k`. -/
theorem apply_doubleCosetOperator_of_forall_exists_conj_mem {P : Subgroup G} [CompactSpace P]
    (hCP : C ≤ P) (hP : TauCeti.HasUnitProOrder A P) {t : G}
    (hopen : IsOpen (((ConjAct.toConjAct t • C).subgroupOf C : Subgroup C) : Set C))
    {c : G → A} {y : V}
    (hyC : y ∈ invariants (ρ.comp C.subtype)) (hyP : ∀ k ∈ P, ρ k y = c k • y)
    (hclear : ∀ m ∈ P, ∃ u ∈ C, t⁻¹ * (u * m) * t ∈ P ∧ c (t⁻¹ * (u * m) * t) = c (u * m))
    {k : G} (hk : k ∈ P) :
    ρ k (ρ.doubleCosetOperator C t y) = c k • ρ.doubleCosetOperator C t y := by
  rw [doubleCosetOperator_apply_eq_relIndex_smul_uOperator ρ C hC hopen hyC, map_nsmul,
    apply_uOperator_of_forall_exists_conj_mem ρ C hC hCP hP hyC hyP hclear hk, smul_comm]

end Eigenspace

end Representation
