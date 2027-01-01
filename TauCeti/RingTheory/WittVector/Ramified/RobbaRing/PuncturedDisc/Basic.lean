/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Injective

import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Topology.Algebra.LinearTopology
import TauCeti.Topology.InverseSystem

/-!
# The ring of functions on a punctured relative period disc

Let `B_[s,r]` be the ring of functions on the relative period annulus with exponents in `[s, r]`
(`TauCeti.RamifiedWittVector.IntervalRing`). The exponent `ρ` corresponds to the geometric radius
`c ^ (1 / ρ)`, where `c` is the value of `π`, so the annuli with exponents in `[s, r]`, for
`0 < s ≤ r`, exhaust the *punctured disc* around the locus `π = 0`, with exponents in `(0, r]`. This
file defines its ring of functions as the inverse limit

```text
B_(0,r] = lim_{s → 0} B_[s,r]
```

along the restriction maps, with the inverse limit topology. A function in `B_(0,r]` restricts to
each annulus with exponents in `[s, t]`, for `0 < s ≤ t ≤ r`, and the norms of these restrictions
define the topology. So `B_(0,r]` is a Fréchet ring: it is complete and Hausdorff, and its
uniformity is countably generated. Every family of annuli with exponents in `[u i, r]`, with the
same outer exponent `r` and with inner exponents `u i` arbitrarily close to `0`, gives the same ring
and the same topology. The fractions `w / πⁿ` of bounded ramified Witt vectors `w` are dense.

The union of the rings `B_(0,r]` over `r` is the relative Robba ring
(`TauCeti.RamifiedWittVector.ExtendedRobbaRing`). An element of `B_(0,r]` has one restriction for
each `s`, with norms that may tend to infinity for `s → 0`; it need not extend to a function with
exponent `0`.

This ring differs from the ring `TauCeti.PuncturedDiscRing` of Laurent series in one variable that
converge on a punctured disc: there is no variable here.

## Main definitions

* `TauCeti.RamifiedWittVector.PuncturedPeriodDiscRing`: the ring `B_(0,r]`.
* `TauCeti.RamifiedWittVector.puncturedDiscToInterval`: restriction `B_(0,r] → B_[s,t]`.
* `TauCeti.RamifiedWittVector.puncturedDiscLift`: the universal property of the inverse limit.
* `TauCeti.RamifiedWittVector.puncturedDiscUniformizer`: the uniformizer `π` as a unit of `B_(0,r]`.
* `TauCeti.RamifiedWittVector.toPuncturedDisc`: the map `W(A⁺) → B_(0,r]` for a subalgebra `A⁺` of
  `{f ≤ 1}`.

## Main results

* `TauCeti.RamifiedWittVector.isUniformInducing_puncturedDiscToInterval`,
  `TauCeti.RamifiedWittVector.existsUnique_puncturedDiscToInterval_eq`: the topology and the
  elements of `B_(0,r]` can be computed with the annuli with exponents in `[u i, r]`, for any family
  of inner exponents `u i` arbitrarily close to `0`.
* `TauCeti.RamifiedWittVector.puncturedDiscToInterval_injective`: restriction to a single annulus is
  injective.
* `TauCeti.RamifiedWittVector.norm_puncturedDiscToInterval_eq_max`: the norm on an annulus is the
  maximum of the norms on the two boundary circles;
  `TauCeti.RamifiedWittVector.norm_puncturedDiscToInterval_comp_eq_max` is the version for vectors.
* `TauCeti.RamifiedWittVector.norm_puncturedDiscToInterval_comp_le`: the maximum norm of a vector on
  an annulus bounds the one on a smaller annulus.
* `TauCeti.RamifiedWittVector.isUnit_puncturedPeriodDiscRing_iff`: a function is invertible if and
  only if its restrictions to the annuli with exponents in `[s, r]` are.
* `TauCeti.RamifiedWittVector.multipliable_puncturedPeriodDiscRing_iff`: convergence of infinite
  products can be checked on the annuli with exponents in `[s, r]`.
* `TauCeti.RamifiedWittVector.hasBasis_nhds_zero_puncturedPeriodDiscRing`: the norms of the
  restrictions define the topology.
* `TauCeti.RamifiedWittVector.dense_setOf_pow_mul_eq_algebraMap_puncturedPeriodDiscRing`: bounded
  vectors are dense after inverting `π`.
* `TauCeti.RamifiedWittVector.exists_pow_mul_eq_algebraMap_norm_puncturedDiscToInterval_sub_lt`,
  `TauCeti.RamifiedWittVector.pow_mul_norm_puncturedDiscToInterval_eq_max`,
  `TauCeti.RamifiedWittVector.pow_mul_norm_puncturedDiscToInterval_self`: approximation by
  fractions `w / πⁿ` on an annulus, and the norms of such fractions on annuli and circles.
* `TauCeti.RamifiedWittVector.puncturedPeriodDiscRing_ringHom_ext`: continuous ring homomorphisms
  from `B_(0,r]` to a semiring with a Hausdorff topology are determined by their values on bounded
  vectors.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 5.1.1, where this ring is the Fréchet completion of the bounded vectors with `π`
  inverted.
* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Annals of Mathematics 186 (2017), Definition 3.2.10.
-/

public section

namespace TauCeti.RamifiedWittVector

open UniformSpace (Completion)
open IsLocalRing OrderDual Set Filter Topology Uniformity

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (r : ℝ)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The compatible families of functions on the annuli with exponents in `[s, r]`, for
`0 < s ≤ r`: the inverse limit of the interval rings, as a subalgebra of their product. -/
noncomputable def puncturedDiscSubalgebra :
    Subalgebra Wᵇ (∀ s : Ioc (0 : ℝ) r,
      IntervalRing hpow hπ hc s.property.1 (s.property.1.trans_le s.property.2)) where
  carrier := {x | ∀ (s t : Ioc (0 : ℝ) r) (h : s.val ≤ t.val),
    intervalRingRestrict hpow hπ hc _ _ h t.property.2 le_rfl (x s) = x t}
  mul_mem' hx hy s t h := by simp [hx s t h, hy s t h]
  add_mem' hx hy s t h := by simp [hx s t h, hy s t h]
  algebraMap_mem' a s t h := by simp

variable {hpow hπ hc r} in
/-- A family of functions on the annuli with exponents in `[s, r]` lies in the inverse limit if and
only if it is compatible with restriction. -/
@[simp]
theorem mem_puncturedDiscSubalgebra_iff {x : ∀ s : Ioc (0 : ℝ) r,
    IntervalRing hpow hπ hc s.property.1 (s.property.1.trans_le s.property.2)} :
    x ∈ puncturedDiscSubalgebra hpow hπ hc r ↔ ∀ (s t : Ioc (0 : ℝ) r) (h : s.val ≤ t.val),
      intervalRingRestrict hpow hπ hc _ _ h t.property.2 le_rfl (x s) = x t := Iff.rfl

/-- **The ring `B_(0,r]` of functions on the punctured relative period disc** with exponents in
`(0, r]`: the inverse limit of the interval rings `B_[s,r]`, for `0 < s ≤ r`. It is trivial for
`r ≤ 0`. -/
-- The body is exposed because the structures below are transferred from the subalgebra along it.
@[expose]
def PuncturedPeriodDiscRing : Type _ := puncturedDiscSubalgebra hpow hπ hc r

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

namespace PuncturedPeriodDiscRing

noncomputable instance : CommRing (D r) :=
  inferInstanceAs (CommRing (puncturedDiscSubalgebra hpow hπ hc r))

noncomputable instance : Algebra Wᵇ (D r) :=
  inferInstanceAs (Algebra Wᵇ (puncturedDiscSubalgebra hpow hπ hc r))

noncomputable instance : Algebra O (D r) :=
  inferInstanceAs (Algebra O (puncturedDiscSubalgebra hpow hπ hc r))

instance : IsScalarTower O Wᵇ (D r) :=
  inferInstanceAs (IsScalarTower O Wᵇ (puncturedDiscSubalgebra hpow hπ hc r))

noncomputable instance : UniformSpace (D r) :=
  inferInstanceAs (UniformSpace (puncturedDiscSubalgebra hpow hπ hc r))

instance : IsUniformAddGroup (D r) :=
  inferInstanceAs (IsUniformAddGroup (puncturedDiscSubalgebra hpow hπ hc r).toSubring.toAddSubgroup)

instance : IsTopologicalRing (D r) :=
  inferInstanceAs (IsTopologicalRing (puncturedDiscSubalgebra hpow hπ hc r).toSubring)

instance : T2Space (D r) :=
  inferInstanceAs (T2Space (puncturedDiscSubalgebra hpow hπ hc r))

instance : CompleteSpace (D r) := by
  refine completeSpace_coe_iff_isComplete.2 (IsClosed.isComplete ?_)
  -- The restriction `B_[s,r] → B_[t,r]` is defined for `s ≤ t`, so the inverse system is indexed by
  -- the inner exponents in reverse order.
  have h := isClosed_setOf_forall_map_eq (ι := (Ioc (0 : ℝ) r)ᵒᵈ) (X := fun i ↦ IntervalRing hpow
    hπ hc (ofDual i).property.1 ((ofDual i).property.1.trans_le (ofDual i).property.2))
    (f := fun i _ h ↦ intervalRingRestrict hpow hπ hc _ _ (ofDual_le_ofDual.2 h)
      (ofDual i).property.2 le_rfl) fun _ _ _ ↦ continuous_intervalRingRestrict ..
  have hdual : Continuous fun (x : ∀ s : Ioc (0 : ℝ) r, IntervalRing hpow hπ hc s.property.1
      (s.property.1.trans_le s.property.2)) (i : (Ioc (0 : ℝ) r)ᵒᵈ) ↦ x (ofDual i) := by fun_prop
  convert h.preimage hdual using 1
  ext x
  simp only [SetLike.mem_coe, mem_puncturedDiscSubalgebra_iff, mem_preimage, mem_ofPred_eq,
    OrderDual.forall, toDual_le_toDual, ofDual_toDual]
  exact forall_comm

end PuncturedPeriodDiscRing

variable {hpow hπ hc r}

variable {s t s' t' : ℝ}

/-- **Restriction from the punctured disc to an annulus** with exponents in `[s, t]`, for
`0 < s ≤ t ≤ r`. The norms of these restrictions define the topology of `B_(0,r]`. -/
noncomputable def puncturedDiscToInterval (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) :
    D r →ₐ[Wᵇ] IntervalRing hpow hπ hc hs (hs.trans_le hst) :=
  (intervalRingRestrict hpow hπ hc hs (hs.trans_le (hst.trans htr)) le_rfl hst htr).comp <|
    (Pi.evalAlgHom Wᵇ (fun s : Ioc (0 : ℝ) r ↦
      IntervalRing hpow hπ hc s.property.1 (s.property.1.trans_le s.property.2))
        ⟨s, hs, hst.trans htr⟩).comp (puncturedDiscSubalgebra hpow hπ hc r).val

private theorem puncturedDiscToInterval_apply (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) (x : D r) :
    puncturedDiscToInterval hs hst htr x =
      intervalRingRestrict hpow hπ hc hs _ le_rfl hst htr (x.val ⟨s, hs, hst.trans htr⟩) := rfl

/-- The restriction of a function on the punctured disc to the annulus with exponents in `[s, r]` is
the member with index `s` of the compatible family that defines the function. -/
theorem puncturedDiscToInterval_eq_val (hs : 0 < s) (hsr : s ≤ r) (x : D r) :
    puncturedDiscToInterval hs hsr le_rfl x = x.val ⟨s, hs, hsr⟩ := by
  rw [puncturedDiscToInterval_apply, intervalRingRestrict_self, AlgHom.id_apply]

/-- Restricting to an annulus and then to a smaller one is restricting to the smaller one. -/
@[simp]
theorem intervalRingRestrict_puncturedDiscToInterval (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    (h₁ : s ≤ s') (h₁₂ : s' ≤ t') (h₂ : t' ≤ t) (x : D r) :
    intervalRingRestrict hpow hπ hc hs _ h₁ h₁₂ h₂ (puncturedDiscToInterval hs hst htr x) =
      puncturedDiscToInterval (hs.trans_le h₁) h₁₂ (h₂.trans htr) x := by
  rw [puncturedDiscToInterval_apply, puncturedDiscToInterval_apply,
    ← mem_puncturedDiscSubalgebra_iff.1 x.property ⟨s, hs, hst.trans htr⟩
      ⟨s', hs.trans_le h₁, h₁₂.trans (h₂.trans htr)⟩ h₁,
    intervalRingRestrict_intervalRingRestrict, intervalRingRestrict_intervalRingRestrict]

@[fun_prop]
theorem continuous_puncturedDiscToInterval (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) :
    Continuous (puncturedDiscToInterval (hpow := hpow) (hπ := hπ) (hc := hc) hs hst htr) := by
  rw [funext (puncturedDiscToInterval_apply hs hst htr)]
  exact (continuous_intervalRingRestrict ..).comp
    ((continuous_apply _).comp continuous_subtypeVal)

/-- The norm of the restriction to an annulus increases with the annulus. -/
theorem norm_puncturedDiscToInterval_le (hs : 0 < s) (htr : t ≤ r) (h₁ : s ≤ s') (h₁₂ : s' ≤ t')
    (h₂ : t' ≤ t) (x : D r) :
    ‖puncturedDiscToInterval (hs.trans_le h₁) h₁₂ (h₂.trans htr) x‖ ≤
      ‖puncturedDiscToInterval hs (h₁.trans (h₁₂.trans h₂)) htr x‖ := by
  rw [← intervalRingRestrict_puncturedDiscToInterval hs _ htr h₁ h₁₂ h₂]
  exact norm_intervalRingRestrict_le ..

/-- Functions on the punctured disc are equal if their restrictions to the annuli with exponents in
`[s, r]` are. -/
@[ext]
theorem PuncturedPeriodDiscRing.ext {x y : D r} (h : ∀ (s : ℝ) (hs : 0 < s) (hsr : s ≤ r),
    puncturedDiscToInterval hs hsr le_rfl x = puncturedDiscToInterval hs hsr le_rfl y) : x = y :=
  Subtype.ext <| funext fun s ↦ by
    simpa only [puncturedDiscToInterval_eq_val] using h s.val s.property.1 s.property.2

/-- **Restriction from the punctured disc to a single annulus is injective.** The annulus can be a
circle. -/
theorem puncturedDiscToInterval_injective (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) :
    Function.Injective
      (puncturedDiscToInterval (hpow := hpow) (hπ := hπ) (hc := hc) hs hst htr) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ PuncturedPeriodDiscRing.ext fun u hu hur ↦ ?_
  -- `x` vanishes on `[s, t]`, hence on `[min u s, r]` and on `[u, r]`.
  have hm : 0 < min u s := lt_min hu hs
  have hmr : min u s ≤ r := (min_le_left _ _).trans hur
  have h0 : puncturedDiscToInterval hm hmr le_rfl x = 0 := by
    refine intervalRingRestrict_injective (min_le_right _ _) hst htr ?_
    rw [intervalRingRestrict_puncturedDiscToInterval, hx, map_zero]
  rw [← intervalRingRestrict_puncturedDiscToInterval hm hmr le_rfl (min_le_left _ _) hur le_rfl,
    h0, map_zero, map_zero]

/-- The norm of a function on an annulus is the maximum of its norms on the two boundary circles. -/
theorem norm_puncturedDiscToInterval_eq_max {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    (x : D r) :
    ‖puncturedDiscToInterval hs hst htr x‖ =
      max ‖puncturedDiscToInterval hs le_rfl (hst.trans htr) x‖
        ‖puncturedDiscToInterval (hs.trans_le hst) le_rfl htr x‖ := by
  rw [norm_eq_max_norm_intervalRingRestrict le_rfl hst hst le_rfl]
  simp only [intervalRingRestrict_puncturedDiscToInterval]

/-- The maximum norm of a vector of functions on an annulus is the maximum of its norms on the two
boundary circles. -/
theorem norm_puncturedDiscToInterval_comp_eq_max {κ : Type*} [Fintype κ] (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r) (y : κ → D r) :
    ‖puncturedDiscToInterval hs hst htr ∘ y‖ =
      max ‖puncturedDiscToInterval hs le_rfl (hst.trans htr) ∘ y‖
        ‖puncturedDiscToInterval (hs.trans_le hst) le_rfl htr ∘ y‖ := by
  refine eq_of_forall_ge_iff fun C ↦ ?_
  rcases lt_or_ge C 0 with hC | hC
  · exact ⟨fun h ↦ absurd (h.trans_lt hC) (norm_nonneg _).not_gt,
      fun h ↦ absurd ((le_max_left _ _).trans_lt (h.trans_lt hC)) (norm_nonneg _).not_gt⟩
  · simp only [max_le_iff, pi_norm_le_iff_of_nonneg hC, Function.comp_apply,
      norm_puncturedDiscToInterval_eq_max hs hst htr, forall_and]

/-- The maximum norm of a vector of functions on an annulus bounds its norm on every smaller
annulus. -/
theorem norm_puncturedDiscToInterval_comp_le {κ : Type*} [Fintype κ] (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r) (h₁ : s ≤ s') (h₁₂ : s' ≤ t') (h₂ : t' ≤ t) (y : κ → D r) :
    ‖puncturedDiscToInterval (hs.trans_le h₁) h₁₂ (h₂.trans htr) ∘ y‖ ≤
      ‖puncturedDiscToInterval hs hst htr ∘ y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ le_trans ?_ (norm_le_pi_norm _ k)
  rw [Function.comp_apply, ← intervalRingRestrict_puncturedDiscToInterval hs hst htr h₁ h₁₂ h₂]
  exact norm_intervalRingRestrict_le ..

/-- **The universal property of `B_(0,r]`**: compatible ring homomorphisms to the rings `B_[s,r]`
come from a ring homomorphism to `B_(0,r]`. -/
noncomputable def puncturedDiscLift {C : Type*} [Semiring C]
    (g : ∀ (s : ℝ) (hs : 0 < s) (hsr : s ≤ r), C →+* IntervalRing hpow hπ hc hs (hs.trans_le hsr))
    (hg : ∀ (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) (x : C),
      intervalRingRestrict hpow hπ hc hs _ hst htr le_rfl (g s hs (hst.trans htr) x) =
        g t (hs.trans_le hst) htr x) : C →+* D r :=
  (RingHom.pi fun s : Ioc (0 : ℝ) r ↦ g s.val s.property.1 s.property.2).codRestrict
    (puncturedDiscSubalgebra hpow hπ hc r) fun x ↦ mem_puncturedDiscSubalgebra_iff.2 fun s t h ↦
      hg s t s.property.1 h t.property.2 x

private theorem val_puncturedDiscLift {C : Type*} [Semiring C]
    {g : ∀ (s : ℝ) (hs : 0 < s) (hsr : s ≤ r), C →+* IntervalRing hpow hπ hc hs (hs.trans_le hsr)}
    (hg : ∀ (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) (x : C),
      intervalRingRestrict hpow hπ hc hs _ hst htr le_rfl (g s hs (hst.trans htr) x) =
        g t (hs.trans_le hst) htr x) (x : C) (s : Ioc (0 : ℝ) r) :
    (puncturedDiscLift g hg x).val s = g s.val s.property.1 s.property.2 x := rfl

@[simp]
theorem puncturedDiscToInterval_puncturedDiscLift {C : Type*} [Semiring C]
    {g : ∀ (s : ℝ) (hs : 0 < s) (hsr : s ≤ r), C →+* IntervalRing hpow hπ hc hs (hs.trans_le hsr)}
    (hg : ∀ (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) (x : C),
      intervalRingRestrict hpow hπ hc hs _ hst htr le_rfl (g s hs (hst.trans htr) x) =
        g t (hs.trans_le hst) htr x) (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) (x : C) :
    puncturedDiscToInterval hs hst htr (puncturedDiscLift g hg x) =
      intervalRingRestrict hpow hπ hc hs _ le_rfl hst htr (g s hs (hst.trans htr) x) := by
  rw [puncturedDiscToInterval_apply, val_puncturedDiscLift]

/-- The uniform structure is by definition induced by the evaluations. This lemma is stated so that
later proofs do not unfold the definition. -/
private theorem isUniformInducing_puncturedDiscToInterval_all :
    IsUniformInducing fun (x : D r) (s : Ioc (0 : ℝ) r) ↦
      puncturedDiscToInterval s.property.1 s.property.2 le_rfl x := by
  have : (fun (x : D r) (s : Ioc (0 : ℝ) r) ↦
      puncturedDiscToInterval s.property.1 s.property.2 le_rfl x) = Subtype.val :=
    funext fun x ↦ funext fun s ↦ puncturedDiscToInterval_eq_val ..
  rw [this]
  exact ⟨rfl⟩

section Cofinal

variable {ι : Type*} {u : ι → ℝ} (hu0 : ∀ i, 0 < u i) (hur : ∀ i, u i ≤ r)
  (hu : ∀ s, 0 < s → s ≤ r → ∃ i, u i ≤ s)

include hu in
/-- **The topology of `B_(0,r]` is determined by the annuli with exponents in `[u i, r]`**, for any
family of inner exponents `u i` that come arbitrarily close to `0`. -/
theorem isUniformInducing_puncturedDiscToInterval :
    IsUniformInducing fun (x : D r) i ↦ puncturedDiscToInterval (hu0 i) (hur i) le_rfl x := by
  choose i hi using hu
  -- All evaluations factor through the given ones by restriction.
  let ρ (y : ∀ i, IntervalRing hpow hπ hc (hu0 i) ((hu0 i).trans_le (hur i))) (s : Ioc (0 : ℝ) r) :=
    intervalRingRestrict hpow hπ hc _ _ (hi s s.property.1 s.property.2) s.property.2 le_rfl (y _)
  refine .of_comp (g := ρ) ?_ ?_ ?_
  · exact uniformContinuous_pi.2 fun i ↦ uniformContinuous_addMonoidHom_of_continuous
      (continuous_puncturedDiscToInterval ..)
  · exact uniformContinuous_pi.2 fun s ↦ (uniformContinuous_addMonoidHom_of_continuous
      (continuous_intervalRingRestrict ..)).comp (Pi.uniformContinuous_proj _ _)
  · simpa only [Function.comp_def, ρ, intervalRingRestrict_puncturedDiscToInterval] using
      isUniformInducing_puncturedDiscToInterval_all

include hu in
/-- **The elements of `B_(0,r]` are determined by the annuli with exponents in `[u i, r]`**, for any
family of inner exponents `u i` that come arbitrarily close to `0`: compatible functions on these
annuli come from a unique function on the punctured disc. -/
theorem existsUnique_puncturedDiscToInterval_eq
    (y : ∀ i, IntervalRing hpow hπ hc (hu0 i) ((hu0 i).trans_le (hur i)))
    (hy : ∀ i j (h : u i ≤ u j),
      intervalRingRestrict hpow hπ hc _ _ h (hur j) le_rfl (y i) = y j) :
    ∃! x : D r, ∀ i, puncturedDiscToInterval (hu0 i) (hur i) le_rfl x = y i := by
  choose i hi using hu
  -- The restriction of `y i` to `[s, r]` does not depend on `i`.
  have key {j k : ι} {s : ℝ} (hj : u j ≤ s) (hk : u k ≤ s) (hsr : s ≤ r) :
      intervalRingRestrict hpow hπ hc _ _ hj hsr le_rfl (y j) =
        intervalRingRestrict hpow hπ hc _ _ hk hsr le_rfl (y k) := by
    wlog h : u j ≤ u k generalizing j k
    · exact (this hk hj (le_of_not_ge h)).symm
    rw [← hy j k h, intervalRingRestrict_intervalRingRestrict]
  let x : D r := ⟨fun s ↦ intervalRingRestrict hpow hπ hc _ _
    (hi s s.property.1 s.property.2) s.property.2 le_rfl (y _),
    mem_puncturedDiscSubalgebra_iff.2 fun s t h ↦ by
      rw [intervalRingRestrict_intervalRingRestrict]
      exact key _ _ t.property.2⟩
  have hx (j : ι) : puncturedDiscToInterval (hu0 j) (hur j) le_rfl x = y j := by
    rw [puncturedDiscToInterval_eq_val]
    exact (key (hi _ (hu0 j) (hur j)) le_rfl (hur j)).trans
      (by rw [intervalRingRestrict_self, AlgHom.id_apply])
  refine ⟨x, hx, fun x' hx' ↦ PuncturedPeriodDiscRing.ext fun s hs hsr ↦ ?_⟩
  have h (z : D r) := intervalRingRestrict_puncturedDiscToInterval (hu0 _) (hur _) le_rfl
    (hi s hs hsr) hsr le_rfl z
  rw [← h, ← h, hx, hx']

end Cofinal

/-- **Units of `B_(0,r]`.** A function on the punctured disc is invertible if and only if its
restrictions to the annuli with exponents in `[s, r]` are. -/
theorem isUnit_puncturedPeriodDiscRing_iff {x : D r} : IsUnit x ↔
    ∀ (s : ℝ) (hs : 0 < s) (hsr : s ≤ r), IsUnit (puncturedDiscToInterval hs hsr le_rfl x) := by
  refine ⟨fun h s hs hsr ↦ h.map _, fun h ↦ ?_⟩
  -- The inverses on the annuli are compatible because restriction preserves inverses.
  obtain ⟨y, hy, -⟩ := existsUnique_puncturedDiscToInterval_eq (hpow := hpow) (hπ := hπ) (hc := hc)
    (u := fun s : Ioc (0 : ℝ) r ↦ s.val) (fun s ↦ s.property.1) (fun s ↦ s.property.2)
    (fun s hs hsr ↦ ⟨⟨s, hs, hsr⟩, le_rfl⟩)
    (fun s ↦ Ring.inverse (puncturedDiscToInterval s.property.1 s.property.2 le_rfl x))
    fun s t hst ↦ by
      rw [(h s.val s.property.1 s.property.2).map_ringInverse,
        intervalRingRestrict_puncturedDiscToInterval]
  refine .of_mul_eq_one y (PuncturedPeriodDiscRing.ext fun s hs hsr ↦ ?_)
  rw [map_mul, hy ⟨s, hs, hsr⟩, Ring.mul_inverse_cancel _ (h s hs hsr), map_one]

/-- A map to `B_(0,r]` is continuous if its composites with the restrictions to the annuli with
exponents in `[s, r]` are. -/
theorem continuous_puncturedPeriodDiscRing_iff {X : Type*} [TopologicalSpace X] {g : X → D r} :
    Continuous g ↔ ∀ (s : ℝ) (hs : 0 < s) (hsr : s ≤ r),
      Continuous fun x ↦ puncturedDiscToInterval hs hsr le_rfl (g x) := by
  rw [isUniformInducing_puncturedDiscToInterval_all.isInducing.continuous_iff, continuous_pi_iff]
  exact ⟨fun h s hs hsr ↦ h ⟨s, hs, hsr⟩, fun h s ↦ h s s.property.1 s.property.2⟩

/-- **Infinite products in `B_(0,r]`.** A family of functions on the punctured disc is multipliable
if and only if its restrictions to the annuli with exponents in `[s, r]` are. -/
theorem multipliable_puncturedPeriodDiscRing_iff {ι : Type*} {x : ι → D r} : Multipliable x ↔
    ∀ (s : ℝ) (hs : 0 < s) (hsr : s ≤ r),
      Multipliable fun i ↦ puncturedDiscToInterval hs hsr le_rfl (x i) := by
  refine ⟨fun h s hs hsr ↦ h.map _ (continuous_puncturedDiscToInterval ..), fun h ↦ ?_⟩
  -- The products on the annuli are compatible because restriction is continuous.
  obtain ⟨y, hy, -⟩ := existsUnique_puncturedDiscToInterval_eq (hpow := hpow) (hπ := hπ) (hc := hc)
    (u := fun s : Ioc (0 : ℝ) r ↦ s.val) (fun s ↦ s.property.1) (fun s ↦ s.property.2)
    (fun s hs hsr ↦ ⟨⟨s, hs, hsr⟩, le_rfl⟩)
    (fun s ↦ ∏' i, puncturedDiscToInterval s.property.1 s.property.2 le_rfl (x i))
    fun s t hst ↦ by
      rw [(h s.val s.property.1 s.property.2).map_tprod _ (continuous_intervalRingRestrict ..)]
      simp only [intervalRingRestrict_puncturedDiscToInterval]
  refine ⟨y, ?_⟩
  rw [HasProd, isUniformInducing_puncturedDiscToInterval_all.isInducing.tendsto_nhds_iff,
    tendsto_pi_nhds]
  intro s
  simp only [Function.comp_def, map_prod, hy]
  exact (h s.val s.property.1 s.property.2).hasProd

/-- For `r ≤ 0` there are no annuli, and the ring is trivial. -/
theorem subsingleton_puncturedPeriodDiscRing (hr : r ≤ 0) : Subsingleton (D r) :=
  ⟨fun _ _ ↦ PuncturedPeriodDiscRing.ext fun _ hs hsr ↦ (hs.not_ge (hsr.trans hr)).elim⟩

/-- The uniform structure is countably generated: a sequence of inner exponents that tends to `0`
suffices. -/
instance : IsCountablyGenerated (𝓤 (D r)) := by
  rcases le_or_gt r 0 with hr | hr
  · have := subsingleton_puncturedPeriodDiscRing (hpow := hpow) (hπ := hπ) (hc := hc) hr
    exact Filter.Subsingleton.of_subsingleton.isCountablyGenerated
  · obtain ⟨u, -, hur, hu⟩ := exists_seq_strictAnti_tendsto' hr
    rw [← (isUniformInducing_puncturedDiscToInterval (fun n ↦ (hur n).1) (fun n ↦ (hur n).2.le)
      fun s hs _ ↦ (hu.eventually_le_const hs).exists).comap_uniformity]
    infer_instance

/-- The topology of `B_(0,r]` is linear over `O`: the open `O`-submodules are a basis of the
neighbourhoods of zero. -/
instance : IsLinearTopology O (D r) :=
  -- The function underlying the linear map `f` is by definition the family of all restrictions.
  Topology.IsInducing.isLinearTopology (f := LinearMap.pi fun s : Ioc (0 : ℝ) r ↦
    ((puncturedDiscToInterval s.property.1 s.property.2 le_rfl).restrictScalars O).toLinearMap)
    isUniformInducing_puncturedDiscToInterval_all.isInducing

/-- The norms of the restrictions to `[s, r]` increase if `s` decreases. -/
private theorem monotone_comap_puncturedDiscToInterval :
    Monotone fun s : Ioc (0 : ℝ) r ↦ comap
      (puncturedDiscToInterval (hpow := hpow) (hπ := hπ) (hc := hc) s.property.1 s.property.2
        le_rfl) (𝓝 0) := fun s t hst ↦ by
  have := (continuous_intervalRingRestrict (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := s.property.1) (hs := s.property.1.trans_le s.property.2) hst t.property.2
      le_rfl).tendsto 0
  rw [map_zero] at this
  refine (comap_mono this.le_comap).trans_eq ?_
  rw [comap_comap]
  exact congrArg (comap · _) (funext fun x ↦ intervalRingRestrict_puncturedDiscToInterval ..)

private theorem nhds_zero_puncturedPeriodDiscRing : 𝓝 (0 : D r) = ⨅ s : Ioc (0 : ℝ) r,
    comap (puncturedDiscToInterval s.property.1 s.property.2 le_rfl) (𝓝 0) := by
  have h := (isUniformInducing_puncturedDiscToInterval_all (hpow := hpow) (hπ := hπ) (hc := hc)
    (r := r)).isInducing.nhds_eq_comap 0
  rw [nhds_pi, Filter.pi, comap_iInf] at h
  simpa only [comap_comap, Function.comp_def, map_zero] using h

/-- **The norms of the restrictions define the topology of `B_(0,r]`**: the sets of functions of
norm less than `ε` on the annulus with exponents in `[s, r]`, for `0 < s ≤ r` and `ε > 0`, are a
basis of the neighbourhoods of zero. -/
theorem hasBasis_nhds_zero_puncturedPeriodDiscRing (hr : 0 < r) :
    (𝓝 (0 : D r)).HasBasis (fun p : Ioc (0 : ℝ) r × ℝ ↦ 0 < p.2) fun p ↦
      {x | ‖puncturedDiscToInterval p.1.property.1 p.1.property.2 le_rfl x‖ < p.2} := by
  have : Nonempty (Ioc (0 : ℝ) r) := ⟨⟨r, hr, le_rfl⟩⟩
  rw [nhds_zero_puncturedPeriodDiscRing]
  exact hasBasis_iInf_of_directed _ _ (fun _ ↦ NormedAddGroup.nhds_zero_basis_norm_lt.comap _)
    monotone_comap_puncturedDiscToInterval.directed_ge

/-! ### Bounded vectors -/

variable (hpow hπ hc r) in
/-- The map to `B_(0,r]` from the bounded vectors with `π` inverted. -/
private noncomputable def ofLocalization :
    Localization.Away (algebraMap O Wᵇ π) →+* D r :=
  puncturedDiscLift (fun _ hs hsr ↦
    (Completion.coeRingHom : IntervalLocalization hpow hπ hc hs (hs.trans_le hsr) →+* _).comp
      (IsLocalization.algEquiv (.powers (algebraMap O Wᵇ π)) (Localization.Away (algebraMap O Wᵇ π))
        (IntervalLocalization hpow hπ hc hs (hs.trans_le hsr))).toRingEquiv.toRingHom)
    fun s t hs hst htr x ↦ by
      obtain ⟨x, m, rfl⟩ := IsLocalization.exists_mk'_eq (.powers (algebraMap O Wᵇ π)) x
      simp [Completion.coeRingHom]

private theorem ofLocalization_algebraMap (x : Wᵇ) :
    ofLocalization hpow hπ hc r (algebraMap _ _ x) = algebraMap Wᵇ (D r) x :=
  PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by
    simp [ofLocalization, Completion.coeRingHom, Completion.algebraMap_def]

private theorem puncturedDiscToInterval_ofLocalization {s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (x : Localization.Away (algebraMap O Wᵇ π)) :
    puncturedDiscToInterval hs hsr le_rfl (ofLocalization hpow hπ hc r x) =
      ((IsLocalization.algEquiv (.powers (algebraMap O Wᵇ π)) _ _ x :
        IntervalLocalization hpow hπ hc hs (hs.trans_le hsr)) :
        IntervalRing hpow hπ hc hs (hs.trans_le hsr)) := by
  simp [ofLocalization, Completion.coeRingHom]

/-- **Bounded vectors are dense in `B_(0,r]` after inverting `π`**: the elements `w / πⁿ`, for
bounded ramified Witt vectors `w`, are dense. -/
theorem dense_setOf_pow_mul_eq_algebraMap_puncturedPeriodDiscRing :
    Dense {x : D r | ∃ (n : ℕ) (w : Wᵇ), algebraMap O (D r) π ^ n * x = algebraMap Wᵇ (D r) w} := by
  intro x
  rcases le_or_gt r 0 with hr | hr
  · have := subsingleton_puncturedPeriodDiscRing (hpow := hpow) (hπ := hπ) (hc := hc) hr
    exact subset_closure ⟨0, 0, Subsingleton.elim _ _⟩
  refine (mem_closure_iff_nhds_basis
    ((hasBasis_nhds_zero_puncturedPeriodDiscRing hr).nhds_of_zero x)).2 ?_
  rintro ⟨⟨s, hs, hsr⟩, ε⟩ hε
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe
    (puncturedDiscToInterval hs hsr le_rfl x) ε hε
  refine ⟨ofLocalization hpow hπ hc r ((IsLocalization.algEquiv
    (.powers (algebraMap O Wᵇ π)) _ _).symm y), ?_, ?_⟩
  · obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (algebraMap O Wᵇ π)
      ((IsLocalization.algEquiv (.powers (algebraMap O Wᵇ π)) _ _).symm y :
        Localization.Away (algebraMap O Wᵇ π))
    refine ⟨n, w, ?_⟩
    rw [IsScalarTower.algebraMap_apply O Wᵇ, ← ofLocalization_algebraMap,
      ← ofLocalization_algebraMap, ← hw, map_mul, map_pow, mul_comm]
  · rwa [mem_ofPred_eq, mem_ofPred_eq, map_sub, puncturedDiscToInterval_ofLocalization,
      AlgEquiv.apply_symm_apply, norm_sub_rev, ← dist_eq_norm]

/-- Every function on the punctured disc can be approximated on a given annulus by fractions
`w / πᵐ` of bounded ramified Witt vectors `w`. -/
theorem exists_pow_mul_eq_algebraMap_norm_puncturedDiscToInterval_sub_lt (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r) {δ : ℝ} (hδ : 0 < δ) (y : D r) :
    ∃ (z : D r) (m : ℕ) (w : Wᵇ), algebraMap O (D r) π ^ m * z = algebraMap Wᵇ (D r) w ∧
      ‖puncturedDiscToInterval hs hst htr (y - z)‖ < δ := by
  obtain ⟨z, ⟨m, w, hz⟩, h⟩ :=
    (dense_setOf_pow_mul_eq_algebraMap_puncturedPeriodDiscRing (hpow := hpow) (hπ := hπ)
      (hc := hc) (r := r)).exists_mem_open
      (U := {z | ‖puncturedDiscToInterval hs hst htr (y - z)‖ < δ})
      (isOpen_lt (by fun_prop) continuous_const) ⟨y, by simpa using hδ⟩
  exact ⟨z, m, w, hz, h⟩

/-- **The norm of a fraction `z = w / πᵐ` on an annulus** is given by the Gauss norms of `w` for the
endpoints. For a circle see `pow_mul_norm_puncturedDiscToInterval_self`. -/
theorem pow_mul_norm_puncturedDiscToInterval_eq_max (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) {m : ℕ}
    {w : Wᵇ} {z : D r} (hz : algebraMap O (D r) π ^ m * z = algebraMap Wᵇ (D r) w) :
    c ^ m * ‖puncturedDiscToInterval hs hst htr z‖ =
      max (gaussNorm f c s (w : RamifiedWittVector π A))
        (gaussNorm f c t (w : RamifiedWittVector π A)) := by
  have h := congr(puncturedDiscToInterval hs hst htr $hz)
  rw [map_mul, map_pow, AlgHom.map_algebraMap, AlgHom.commutes] at h
  rw [← norm_algebraMap_self_pow_mul_intervalRing, h, norm_algebraMap_intervalRing]

/-- **The norm of a fraction `z = w / πᵐ` on a circle** is given by the Gauss norm of `w`. -/
theorem pow_mul_norm_puncturedDiscToInterval_self (hs : 0 < s) (hsr : s ≤ r) {m : ℕ} {w : Wᵇ}
    {z : D r} (hz : algebraMap O (D r) π ^ m * z = algebraMap Wᵇ (D r) w) :
    c ^ m * ‖puncturedDiscToInterval hs le_rfl hsr z‖ =
      gaussNorm f c s (w : RamifiedWittVector π A) := by
  rw [pow_mul_norm_puncturedDiscToInterval_eq_max hs le_rfl hsr hz, max_self]

/-- **`π` is a unit** in the ring of functions on the punctured disc. -/
theorem isUnit_algebraMap_self_puncturedPeriodDiscRing : IsUnit (algebraMap O (D r) π) := by
  rw [IsScalarTower.algebraMap_apply O Wᵇ, ← ofLocalization_algebraMap]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

variable (hpow hπ hc r) in
/-- The uniformizer `π` as a unit of `B_(0,r]`. -/
noncomputable def puncturedDiscUniformizer : (D r)ˣ :=
  (isUnit_algebraMap_self_puncturedPeriodDiscRing (hpow := hpow) (hπ := hπ) (hc := hc)).unit

@[simp]
theorem coe_puncturedDiscUniformizer :
    (puncturedDiscUniformizer hpow hπ hc r : D r) = algebraMap O (D r) π :=
  IsUnit.unit_spec _

/-- Restriction to an annulus preserves the integer powers of `π`. -/
@[simp]
theorem puncturedDiscToInterval_puncturedDiscUniformizer_zpow {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r) (n : ℤ) :
    puncturedDiscToInterval hs hst htr
        ((puncturedDiscUniformizer hpow hπ hc r ^ n : (D r)ˣ) : D r) =
      ((intervalRingUniformizer hpow hπ hc hs (hs.trans_le hst) ^ n :
        (IntervalRing hpow hπ hc hs (hs.trans_le hst))ˣ) : IntervalRing hpow hπ hc _ _) :=
  Units.map_val_zpow (by simp [IsScalarTower.algebraMap_apply O Wᵇ (D r),
    IsScalarTower.algebraMap_apply O Wᵇ (IntervalRing hpow hπ hc hs _)]) n

/-- Restriction to an annulus preserves the inverses of the integer powers of `π`. This is the
simp-normal form of `puncturedDiscToInterval_puncturedDiscUniformizer_zpow` for negated exponents.
-/
@[simp]
theorem puncturedDiscToInterval_puncturedDiscUniformizer_zpow_inv {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (htr : t ≤ r) (n : ℤ) :
    puncturedDiscToInterval hs hst htr
        (((puncturedDiscUniformizer hpow hπ hc r ^ n)⁻¹ : (D r)ˣ) : D r) =
      (((intervalRingUniformizer hpow hπ hc hs (hs.trans_le hst) ^ n)⁻¹ :
        (IntervalRing hpow hπ hc hs (hs.trans_le hst))ˣ) : IntervalRing hpow hπ hc _ _) := by
  simpa only [zpow_neg] using puncturedDiscToInterval_puncturedDiscUniformizer_zpow hs hst htr (-n)

/-- Restriction to an annulus preserves the inverse of `π`. -/
@[simp]
theorem puncturedDiscToInterval_puncturedDiscUniformizer_inv {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r) :
    puncturedDiscToInterval hs hst htr
        (((puncturedDiscUniformizer hpow hπ hc r)⁻¹ : (D r)ˣ) : D r) =
      (((intervalRingUniformizer hpow hπ hc hs (hs.trans_le hst))⁻¹ :
        (IntervalRing hpow hπ hc hs (hs.trans_le hst))ˣ) : IntervalRing hpow hπ hc _ _) := by
  simpa only [zpow_one] using
    puncturedDiscToInterval_puncturedDiscUniformizer_zpow_inv hs hst htr 1

variable (hpow hπ hc r) in
/-- The map `W(A⁺) → B_(0,r]`, for a subalgebra `A⁺` of `A` on which `f ≤ 1`. -/
noncomputable def toPuncturedDisc {A' : Subalgebra O A} (hA' : ∀ a ∈ A', f a ≤ 1) :
    RamifiedWittVector π A' →ₐ[O] D r :=
  (IsScalarTower.toAlgHom O Wᵇ (D r)).comp (mapBounded _ _ hπ hA')

section ToPuncturedDisc

variable {A' : Subalgebra O A} {hA' : ∀ a ∈ A', f a ≤ 1}

theorem toPuncturedDisc_apply (x : RamifiedWittVector π A') :
    toPuncturedDisc hpow hπ hc r hA' x = algebraMap Wᵇ (D r) (mapBounded _ _ hπ hA' x) :=
  (rfl)

/-- On each annulus, the map `W(A⁺) → B_(0,r]` is the map `W(A⁺) → B_[s,t]`. -/
@[simp]
theorem puncturedDiscToInterval_toPuncturedDisc (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    (x : RamifiedWittVector π A') :
    puncturedDiscToInterval hs hst htr (toPuncturedDisc hpow hπ hc r hA' x) =
      toIntervalRing hpow hπ hc hs (hs.trans_le hst) hA' x := by
  rw [toPuncturedDisc_apply, AlgHom.commutes, toIntervalRing_apply]

end ToPuncturedDisc

/-- Continuous ring homomorphisms from `B_(0,r]` to a semiring with a Hausdorff topology are
determined by their values on bounded vectors. -/
theorem puncturedPeriodDiscRing_ringHom_ext {S : Type*} [Semiring S] [TopologicalSpace S]
    [T2Space S] {g h : D r →+* S} (hg : Continuous g) (hh : Continuous h)
    (H : ∀ x, g (algebraMap Wᵇ (D r) x) = h (algebraMap Wᵇ (D r) x)) : g = h := by
  refine DFunLike.ext' (hg.ext_on dense_setOf_pow_mul_eq_algebraMap_puncturedPeriodDiscRing hh ?_)
  rintro x ⟨n, w, hx⟩
  have hπ' : g (algebraMap O (D r) π) = h (algebraMap O (D r) π) := by
    rw [IsScalarTower.algebraMap_apply O Wᵇ, H]
  refine ((isUnit_algebraMap_self_puncturedPeriodDiscRing.map g).pow n).mul_left_cancel ?_
  rw [← map_pow, ← map_mul, hx, H, ← hx, map_mul, map_pow, map_pow, hπ']

/-- If `f` is a norm, then bounded vectors embed into `B_(0,r]`, for `r > 0`. -/
theorem algebraMap_puncturedPeriodDiscRing_injective (hr : 0 < r) (hdef : ∀ a, f a = 0 → a = 0) :
    Function.Injective (algebraMap Wᵇ (D r)) := by
  have := algebraMap_intervalRing_injective hpow hπ hc hr hr hdef
  refine .of_comp (f := puncturedDiscToInterval hr le_rfl le_rfl) ?_
  simpa only [Function.comp_def, AlgHom.commutes] using this

end TauCeti.RamifiedWittVector
