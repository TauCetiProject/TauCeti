/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.Continuous.AlmostInvariant
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Representations induced from subgroups of finite index

Let `K` be a subgroup of finite index in a group `G` and `π` a representation of `K` on a normed
group `V` which is a module over a ring. The induced representation `ContRepresentation.induced π`
of `G` acts on the space `PiLp 2 (fun _ : G ⧸ K ↦ V)` of `V`-valued functions on the cosets, with
the `L²` norm, by

`(induced π g f) (g • x) = π (outCocycle g x) (f x)`,

where `QuotientGroup.outCocycle g x = (g • x).out⁻¹ * g * x.out ∈ K` is the cocycle of the
translation action relative to the chosen coset representatives. This is the usual model of
`Ind_K^G π` as functions `φ : G → V` with `φ (g * k) = π k⁻¹ (φ g)`, read off on the chosen
representatives.

Induction from a subgroup of finite index preserves unitarity and almost invariant vectors: an
almost invariant unit vector `ξ` of `π` spread evenly over the cosets is almost invariant for
`induced π`, since the finitely many cocycle values of a finite set of elements move `ξ` only a
little. In the other direction, a vector `f` fixed by a normal subgroup `Λ` of `G` has each of its
values `f x` fixed by `Λ ∩ K`. These two facts transfer relative property (T) from a group to its
subgroups of finite index.

The function `φ` of `f` in the usual model is `g ↦ ContRepresentation.inducedEval π g f`. It does
not depend on the chosen representatives in its two characteristic properties: it is right
`K`-equivariant (`ContRepresentation.inducedEval_mul`), and `G` acts on it by left translation
(`ContRepresentation.inducedEval_induced`). If `K` is open and `π` is strongly continuous, then `φ`
is continuous and `induced π` is strongly continuous.

## Main declarations

* `ContRepresentation.induced`: the representation induced from a subgroup of finite index.
* `ContRepresentation.induced_apply_smul`: its defining formula.
* `ContRepresentation.inducedEval`: evaluation at `g : G` in the function model.
* `ContRepresentation.inducedMk`: the vector with prescribed values in the function model at one
  representative of each coset.
* `ContRepresentation.inducedSingle`: the vector supported on one coset in the function model;
  `ContRepresentation.eq_inducedSingle` characterizes it by its values.
* `ContRepresentation.inducedEval_one_induced`,
  `ContRepresentation.inducedEval_induced_of_conj_eq`: the action of `K` on the value at `1`, and of
  `k ∈ K` on the value at `s` when `s⁻¹ * k * s ∈ K`.
* `ContRepresentation.induced_apply_eq_smul_of_mem_center`: central elements of `G` in `K` act on
  `induced π` by the same scalars as on `V`.
* `ContRepresentation.continuous_induced_apply`: induction from an open subgroup of finite index
  preserves strong continuity.
* `ContRepresentation.isUnitary_induced`: induction preserves unitarity.
* `ContRepresentation.inner_induced_inducedSingle_one`,
  `ContRepresentation.inner_induced_inducedSingle_one_of_notMem`: for unitary `π`, the
  coefficients at elements of `K` on functions supported on `K` are those of `π`; for every `π`, the
  coefficients on such functions vanish off `K`.
* `ContRepresentation.hasAlmostInvariantVectors_induced`: induction preserves almost invariant
  vectors.
* `ContRepresentation.apply_mem_invariants_of_mem_invariants_induced`: the values of a vector of
  `induced π` fixed by a normal subgroup `Λ` are fixed by `Λ ∩ K`.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press
  (2008), §E.1 and Theorem 1.7.1.
-/

public section

noncomputable section

open QuotientGroup

namespace ContRepresentation

section Ring

variable {𝕜 G V : Type*} [Ring 𝕜] [Group G] [NormedAddCommGroup V] [Module 𝕜 V]
  {K : Subgroup G} [Fintype (G ⧸ K)]

/-- The operator by which `g` acts on the induced representation. -/
private def inducedOp (π : ContRepresentation 𝕜 K V) (g : G) :
    (PiLp 2 fun _ : G ⧸ K ↦ V) →L[𝕜] PiLp 2 fun _ : G ⧸ K ↦ V :=
  (PiLp.continuousLinearEquiv 2 𝕜 fun _ : G ⧸ K ↦ V).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun y ↦
      π (outCocycle g (g⁻¹ • y)) ∘L PiLp.proj 2 (fun _ : G ⧸ K ↦ V) (g⁻¹ • y)

omit [Fintype (G ⧸ K)] in
private theorem inducedOp_apply (π : ContRepresentation 𝕜 K V) (g : G)
    (f : PiLp 2 fun _ : G ⧸ K ↦ V) (y : G ⧸ K) :
    inducedOp π g f y = π (outCocycle g (g⁻¹ • y)) (f (g⁻¹ • y)) :=
  (rfl)

/-- The representation of `G` induced from a representation `π` of a subgroup `K` of finite
index: `G` acts on `V`-valued functions on `G ⧸ K` by
`(induced π g f) (g • x) = π (outCocycle g x) (f x)`. -/
def induced (π : ContRepresentation 𝕜 K V) : ContRepresentation 𝕜 G (PiLp 2 fun _ : G ⧸ K ↦ V) :=
  .ofMonoidHom
    { toFun := inducedOp π
      map_one' := by
        ext f y
        simp [inducedOp_apply]
      map_mul' g h := by
        ext f y
        simp [inducedOp_apply, outCocycle_mul, mul_smul] }

variable (π : ContRepresentation 𝕜 K V)

/-- The value of `induced π g f` at a coset `y`. -/
theorem induced_apply_apply (g : G) (f : PiLp 2 fun _ : G ⧸ K ↦ V) (y : G ⧸ K) :
    induced π g f y = π (outCocycle g (g⁻¹ • y)) (f (g⁻¹ • y)) :=
  (rfl)

/-- The defining formula of the induced representation: `g` carries the value of `f` at `x`, twisted
by the cocycle, to the coset `g • x`. -/
@[simp]
theorem induced_apply_smul (g : G) (f : PiLp 2 fun _ : G ⧸ K ↦ V) (x : G ⧸ K) :
    induced π g f (g • x) = π (outCocycle g x) (f x) := by
  rw [induced_apply_apply, inv_smul_smul]

/-- A vector of the induced representation is fixed by `g` exactly when `g` carries its value at
each coset `x`, twisted by the cocycle, to its value at `g • x`. -/
theorem induced_apply_eq_self_iff (g : G) (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    induced π g f = f ↔ ∀ x, f (g • x) = π (outCocycle g x) (f x) := by
  refine ⟨fun h x ↦ by rw [← induced_apply_smul, h], fun h ↦ ?_⟩
  ext y
  rw [induced_apply_apply, ← h, smul_inv_smul]

/-- If a vector of the induced representation is fixed by every element of a normal subgroup `Λ`
of `G`, then each of its values is fixed by `Λ ∩ K`. -/
theorem apply_mem_invariants_of_mem_invariants_induced {Λ : Subgroup G} [Λ.Normal]
    {f : PiLp 2 fun _ : G ⧸ K ↦ V} (hf : f ∈ ((induced π).restrict Λ.subtype).invariants)
    (x : G ⧸ K) : f x ∈ (π.restrict (Λ.subgroupOf K).subtype).invariants := by
  rintro ⟨k, hk⟩
  -- The conjugate `l = x.out * k * x.out⁻¹` lies in `Λ`, fixes the coset `x` and has cocycle `k`
  -- there, so the fixed-point equation of `f` at `l` and `x` reads `f x = π k (f x)`.
  set l : G := x.out * k * x.out⁻¹
  have hl : l ∈ Λ := ‹Λ.Normal›.conj_mem _ (Subgroup.mem_subgroupOf.mp hk) _
  have hlx : l • x = x := by
    conv_lhs => rw [← out_eq' x]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, show l * x.out = x.out * k by simp [l],
      mk_mul_of_mem _ k.property, out_eq']
  have hc : outCocycle l x = k := by
    ext
    rw [coe_outCocycle, hlx]
    simp [l, mul_assoc]
  have hfx := (induced_apply_eq_self_iff π l f).mp (hf ⟨l, hl⟩) x
  rw [hlx, hc] at hfx
  exact hfx.symm

/-! ### The function model -/

omit [Fintype (G ⧸ K)] in
/-- Evaluation at `g : G` of a vector `f` of the induced representation, regarded as a function
`φ : G → V` with `φ (g * k) = π k⁻¹ (φ g)`: the value `f (g K)` moved from the chosen representative
of the coset of `g` to `g`. -/
def inducedEval (g : G) : (PiLp 2 fun _ : G ⧸ K ↦ V) →L[𝕜] V :=
  π (sectionOffset Quotient.out out_eq' g)⁻¹ ∘L PiLp.proj 2 (fun _ : G ⧸ K ↦ V) (g : G ⧸ K)

omit [Fintype (G ⧸ K)] in
/-- Unfolding lemma for `ContRepresentation.inducedEval`. -/
theorem inducedEval_apply (g : G) (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    inducedEval π g f = π (sectionOffset Quotient.out out_eq' g)⁻¹ (f (g : G ⧸ K)) :=
  (rfl)

omit [Fintype (G ⧸ K)] in
/-- At the chosen representative of a coset, `inducedEval` is the value at that coset. -/
@[simp]
theorem inducedEval_out (x : G ⧸ K) (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    inducedEval π x.out f = f x := by
  rw [inducedEval_apply, sectionOffset_section, inv_one, map_one, one_apply_eq_self, out_eq']

omit [Fintype (G ⧸ K)] in
/-- The functions `g ↦ inducedEval π g f` satisfy `φ (g * k) = π k⁻¹ (φ g)` for `k ∈ K`. -/
theorem inducedEval_mul (g : G) (k : K) (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    inducedEval π (g * k) f = π k⁻¹ (inducedEval π g f) := by
  rw [inducedEval_apply, inducedEval_apply, sectionOffset_mul, mul_inv_rev, map_mul,
    mul_apply_eq_comp, mk_mul_of_mem _ k.property]

/-- In the function model, `G` acts by left translation: `(g φ) (a) = φ (g⁻¹ * a)`. -/
@[simp]
theorem inducedEval_induced (g a : G) (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    inducedEval π a (induced π g f) = inducedEval π (g⁻¹ * a) f := by
  -- both sides are values of `f` at the coset of `g⁻¹ * a`, moved by the same element of `K`
  rw [inducedEval_apply, inducedEval_apply, induced_apply_apply, ← mul_apply_eq_comp, ← map_mul,
    MulAction.Quotient.smul_mk, smul_eq_mul]
  congr 2
  ext
  have h : g • ((g⁻¹ * a : G) : G ⧸ K) = (a : G ⧸ K) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_sectionOffset, coe_outCocycle, h]
  group

/-- On the value at `s`, an element `k` with `s⁻¹ * k * s = l ∈ K` acts through `π l`. -/
theorem inducedEval_induced_of_conj_eq {s : G} {k l : K} (h : s⁻¹ * (k : G) * s = l)
    (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    inducedEval π s (induced π (k : G) f) = π l (inducedEval π s f) := by
  have hs : (k : G)⁻¹ * s = s * (l⁻¹ : K) := by
    rw [InvMemClass.coe_inv, ← h]
    group
  rw [inducedEval_induced, hs, inducedEval_mul, inv_inv]

/-- On the value at `1`, the subgroup `K` acts through `π`. -/
theorem inducedEval_one_induced (k : K) (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    inducedEval π 1 (induced π (k : G) f) = π k (inducedEval π 1 f) :=
  inducedEval_induced_of_conj_eq π (by simp) f

/-- A central element of `G` lying in `K` which acts on `V` by a scalar acts on the induced
representation by the same scalar. -/
theorem induced_apply_eq_smul_of_mem_center {k : K} (hk : (k : G) ∈ Subgroup.center G) {c : 𝕜}
    (hc : ∀ v, π k v = c • v) (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    induced π (k : G) f = c • f := by
  ext x
  have h : x.out⁻¹ * (k : G) * x.out = k := by
    rw [mul_assoc, ← Subgroup.mem_center_iff.1 hk, inv_mul_cancel_left]
  rw [← inducedEval_out π x (induced π _ f), inducedEval_induced_of_conj_eq π h, hc,
    inducedEval_out, PiLp.smul_apply]

omit [Fintype (G ⧸ K)] in
/-- A vector of the induced representation is determined by its values in the function model at
one element of each coset. -/
theorem ext_inducedEval {t : G ⧸ K → G} (ht : ∀ x, (t x : G ⧸ K) = x)
    {f f' : PiLp 2 fun _ : G ⧸ K ↦ V}
    (h : ∀ x, inducedEval π (t x) f = inducedEval π (t x) f') : f = f' := by
  ext x
  have hx := congrArg (π (sectionOffset Quotient.out out_eq' (t x))) (h x)
  simpa only [inducedEval_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    one_apply_eq_self, ht] using hx

/-- The vector of the induced representation whose value in the function model at the
representative `t x` of each coset `x` is `v x`. -/
def inducedMk (t : G ⧸ K → G) (v : G ⧸ K → V) : PiLp 2 fun _ : G ⧸ K ↦ V :=
  WithLp.toLp 2 fun x ↦ π (sectionOffset Quotient.out out_eq' (t x)) (v x)

omit [Fintype (G ⧸ K)] in
/-- The characteristic property of `ContRepresentation.inducedMk`. -/
theorem inducedEval_inducedMk {t : G ⧸ K → G} (ht : ∀ x, (t x : G ⧸ K) = x) (v : G ⧸ K → V)
    (x : G ⧸ K) : inducedEval π (t x) (inducedMk π t v) = v x := by
  rw [inducedEval_apply, ht x, inducedMk, PiLp.toLp_apply, ← mul_apply_eq_comp, ← map_mul,
    inv_mul_cancel, map_one, one_apply_eq_self]

omit [Fintype (G ⧸ K)] in
open scoped Classical in
/-- The vector `ι_b v` of the induced representation which in the function model is supported on the
coset `b K` and has value `v` at `b`. -/
def inducedSingle (b : G) : V →L[𝕜] PiLp 2 fun _ : G ⧸ K ↦ V :=
  PiLp.singleCLM 2 𝕜 (fun _ : G ⧸ K ↦ V) (b : G ⧸ K) ∘L π (sectionOffset Quotient.out out_eq' b)

omit [Fintype (G ⧸ K)] in
/-- The function `ι_b v` has value `v` at `b`. -/
@[simp]
theorem inducedEval_inducedSingle_self (b : G) (v : V) :
    inducedEval π b (inducedSingle π b v) = v := by
  classical
  simp [inducedEval_apply, inducedSingle, ← mul_apply_eq_comp, ← map_mul, -map_inv]

omit [Fintype (G ⧸ K)] in
/-- The function `ι_b v` vanishes off the coset `b K`. -/
theorem inducedEval_inducedSingle_of_ne {a b : G} (h : (a : G ⧸ K) ≠ b) (v : V) :
    inducedEval π a (inducedSingle π b v) = 0 := by
  classical
  simp [inducedEval_apply, inducedSingle, h]

variable {π} in
omit [Fintype (G ⧸ K)] in
/-- A function with value `v` at `b` which vanishes off the coset `b K` is `ι_b v`. -/
theorem eq_inducedSingle {b : G} {v : V} {f : PiLp 2 fun _ : G ⧸ K ↦ V}
    (hb : inducedEval π b f = v) (h0 : ∀ a : G, (a : G ⧸ K) ≠ b → inducedEval π a f = 0) :
    f = inducedSingle π b v := by
  refine ext_inducedEval π (t := Quotient.out) out_eq' fun x ↦ ?_
  by_cases hx : x = (b : G ⧸ K)
  · obtain ⟨k, hk⟩ := mk_out_eq_mul K b
    rw [hx, hk, inducedEval_mul, inducedEval_mul, hb, inducedEval_inducedSingle_self]
  · have hx' : (x.out : G ⧸ K) ≠ b := by rwa [out_eq']
    rw [h0 _ hx', inducedEval_inducedSingle_of_ne π hx']

/-- `G` permutes the functions `ι_b v` by left translation: `g ι_b v = ι_{g b} v`. -/
@[simp]
theorem induced_inducedSingle (g b : G) (v : V) :
    induced π g (inducedSingle π b v) = inducedSingle π (g * b) v := by
  refine eq_inducedSingle ?_ fun a ha ↦ ?_
  · rw [inducedEval_induced, inv_mul_cancel_left, inducedEval_inducedSingle_self]
  · rw [inducedEval_induced, inducedEval_inducedSingle_of_ne]
    intro h
    refine ha ?_
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, ← h, MulAction.Quotient.smul_mk, smul_eq_mul,
      mul_inv_cancel_left]

omit [Fintype (G ⧸ K)] in
/-- `ι_{b k} v = ι_b (π k v)` for `k ∈ K`. -/
theorem inducedSingle_mul (b : G) (k : K) (v : V) :
    inducedSingle π (b * k) v = inducedSingle π b (π k v) := by
  refine eq_inducedSingle ?_ fun a ha ↦ inducedEval_inducedSingle_of_ne π ?_ v
  · have h := inducedEval_mul π (b * k) k⁻¹ (inducedSingle π (b * k) v)
    rwa [InvMemClass.coe_inv, mul_inv_cancel_right, inv_inv, inducedEval_inducedSingle_self] at h
  · rwa [mk_mul_of_mem _ k.property]

/-- Every vector of the induced representation is the sum of the functions `ι_{x} (f x)`, over the
chosen representatives of the cosets `x`. -/
theorem sum_inducedSingle_out (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    ∑ x : G ⧸ K, inducedSingle π x.out (f x) = f := by
  classical
  simp [inducedSingle, sectionOffset_section, PiLp.univ_sum_single]

variable {π} in
omit [Fintype (G ⧸ K)] in
/-- For a strongly continuous representation of an open subgroup, the functions of the function
model are continuous. -/
theorem continuous_inducedEval [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsOpen (K : Set G)) (hπ : ∀ v, Continuous fun k ↦ π k v)
    (f : PiLp 2 fun _ : G ⧸ K ↦ V) : Continuous fun g ↦ inducedEval π g f := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  -- near `a` the function is `a * k ↦ π k⁻¹ (φ a)`
  have hemb : Topology.IsOpenEmbedding fun k : K ↦ a * (k : G) :=
    (Homeomorph.mulLeft a).isOpenEmbedding.comp hK.isOpenEmbedding_subtypeVal
  have h : Continuous ((fun g ↦ inducedEval π g f) ∘ fun k : K ↦ a * (k : G)) := by
    simp only [Function.comp_def, inducedEval_mul]
    exact (hπ _).comp continuous_inv
  simpa using hemb.continuousAt_iff.1 (h.continuousAt (x := 1))

variable {π} in
/-- **Induction preserves strong continuity**, for an open subgroup of finite index. -/
theorem continuous_induced_apply [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsOpen (K : Set G)) (hπ : ∀ v, Continuous fun k ↦ π k v)
    (f : PiLp 2 fun _ : G ⧸ K ↦ V) : Continuous fun g ↦ induced π g f := by
  refine (PiLp.continuous_toLp 2 fun _ : G ⧸ K ↦ V).comp (f := fun g x ↦ induced π g f x)
    (continuous_pi fun x ↦ ?_)
  simp only [← inducedEval_out π x (induced π _ f), inducedEval_induced]
  exact (continuous_inducedEval hK hπ f).comp (continuous_inv.mul continuous_const)

end Ring

/-! ### Almost invariant vectors -/

section AlmostInvariant

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {K : Subgroup G} [Fintype (G ⧸ K)] {π : ContRepresentation 𝕜 K V}

/-- Induction from a subgroup of finite index preserves almost invariant vectors: an almost
invariant unit vector, spread evenly over the cosets, is almost invariant for the induced
representation. -/
theorem hasAlmostInvariantVectors_induced (h : π.HasAlmostInvariantVectors) :
    (induced π).HasAlmostInvariantVectors := by
  classical
  refine (hasAlmostInvariantVectors_def _).mpr fun F ε hε ↦ ?_
  -- Choose `ξ` almost invariant under the finitely many cocycle values of elements of `F`.
  obtain ⟨ξ, hξ1, hξ⟩ := (hasAlmostInvariantVectors_def π).mp h
    ((F ×ˢ Finset.univ).image fun p ↦ outCocycle p.1 p.2) ε hε
  have hn : (0 : ℝ) < Fintype.card (G ⧸ K) := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℝ := (Real.sqrt (Fintype.card (G ⧸ K)))⁻¹
  have hc : c ^ 2 * Fintype.card (G ⧸ K) = 1 := by
    rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  have hc0 : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hn)
  refine ⟨WithLp.toLp 2 fun _ ↦ (c : 𝕜) • ξ, ?_, fun g hg ↦ ?_⟩
  · have h2 : ‖WithLp.toLp 2 fun _ : G ⧸ K ↦ (c : 𝕜) • ξ‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [norm_smul, hξ1, abs_of_pos hc0, mul_comm _ (c ^ 2), hc]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  · have h2 : ‖induced π g (WithLp.toLp 2 fun _ : G ⧸ K ↦ (c : 𝕜) • ξ) -
        WithLp.toLp 2 fun _ ↦ (c : 𝕜) • ξ‖ ^ 2 < ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [PiLp.sub_apply, induced_apply_apply, map_smul, ← smul_sub, norm_smul,
        RCLike.norm_ofReal, abs_of_pos hc0, mul_pow]
      calc ∑ y : G ⧸ K, c ^ 2 * ‖π (outCocycle g (g⁻¹ • y)) ξ - ξ‖ ^ 2
          < ∑ _y : G ⧸ K, c ^ 2 * ε ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ ?_
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            refine pow_lt_pow_left₀ (hξ _ ?_) (norm_nonneg _) two_ne_zero
            exact Finset.mem_image.mpr ⟨(g, g⁻¹ • y), by simp [hg], rfl⟩
        _ = ε ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            linear_combination ε ^ 2 * hc
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp h2

end AlmostInvariant

section Unitary

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {K : Subgroup G} [Fintype (G ⧸ K)] {π : ContRepresentation 𝕜 K V}

/-- Induction from a subgroup of finite index preserves unitarity. -/
theorem isUnitary_induced (hπ : π.IsUnitary) : (induced π).IsUnitary := by
  refine (isUnitary_iff_norm_map _).mpr fun g f ↦ ?_
  have h : ‖induced π g f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [induced_apply_apply, hπ.norm_map]
    exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun y ↦ rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

open scoped InnerProductSpace

variable (π) in
/-- The functions `ι_a v` and `ι_b w` supported on different cosets are orthogonal. -/
theorem inner_inducedSingle_of_ne {a b : G} (h : (a : G ⧸ K) ≠ b) (v w : V) :
    ⟪inducedSingle π a v, inducedSingle π b w⟫_𝕜 = 0 := by
  classical
  simp [inducedSingle, PiLp.inner_apply, PiLp.single_apply, apply_ite, h.symm]

/-- For a unitary representation, `v ↦ ι_b v` preserves inner products. -/
@[simp]
theorem inner_inducedSingle_self (hπ : π.IsUnitary) (b : G) (v w : V) :
    ⟪inducedSingle π b v, inducedSingle π b w⟫_𝕜 = ⟪v, w⟫_𝕜 := by
  classical
  simp [inducedSingle, PiLp.inner_apply, PiLp.single_apply, apply_ite, hπ.inner_map_map]

/-- For a unitary representation `π` and `k ∈ K`, the coefficient at `k` of the induced
representation on functions supported on `K` is the coefficient of `π`. -/
theorem inner_induced_inducedSingle_one (hπ : π.IsUnitary) (k : K) (v w : V) :
    ⟪induced π k (inducedSingle π 1 v), inducedSingle π 1 w⟫_𝕜 = ⟪π k v, w⟫_𝕜 := by
  rw [induced_inducedSingle, mul_one, ← one_mul (k : G), inducedSingle_mul,
    inner_inducedSingle_self hπ]

variable (π) in
/-- For `g ∉ K`, the coefficient at `g` of the induced representation on functions supported on `K`
vanishes. -/
theorem inner_induced_inducedSingle_one_of_notMem {g : G} (hg : g ∉ K) (v w : V) :
    ⟪induced π g (inducedSingle π 1 v), inducedSingle π 1 w⟫_𝕜 = 0 := by
  rw [induced_inducedSingle, mul_one]
  exact inner_inducedSingle_of_ne π (fun h ↦ hg (by simpa using QuotientGroup.eq.1 h.symm)) v w

end Unitary

end ContRepresentation
