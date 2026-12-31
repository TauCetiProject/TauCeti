/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal
public import TauCeti.RepresentationTheory.LSPath.IntegralEndpoint
public import TauCeti.RepresentationTheory.LSPath.StringLength
import TauCeti.Algebra.Order.Floor.MinMax
import TauCeti.Data.Set.OptionRestrict
import TauCeti.RepresentationTheory.LSPath.Concatenation
import TauCeti.RepresentationTheory.LSPath.PartialInverse
import TauCeti.RepresentationTheory.LSPath.StraightString

/-!
# The Kashiwara crystal of piecewise linear paths over a Cartan datum

Let `D` be a Cartan datum, realized in a vector space `V` over a linearly ordered field with an
integer floor function: an injective additive homomorphism `r : X →+ V` and linear functionals `Fᵢ`
on `V` with `Fᵢ (r x) = ⟨x, hᵢ⟩`. Littelmann's root operators for the simple roots make the
piecewise linear paths in `V` with endpoint in `r(X)` into a seminormal crystal over `D`, with the
endpoint as weight. If `h` is the minimum of the height `Fᵢ ∘ π`, then `eᵢ` can be applied to `π`
exactly `⌊-h⌋` times and `fᵢ` exactly `⌊Fᵢ(π(1)) - h⌋` times.

The heights need not be integers. Concatenation always satisfies the formulas for the weight and
the string functions of a tensor product. It satisfies the formulas for `eᵢ` and `fᵢ` when the
minimal heights of the two paths differ by an integer, for example when both are integers.

The straight path to `x` has minimal height `min(0, ⟨x, hᵢ⟩)`. If `⟨x, hᵢ⟩ = p ≥ 0`, then
`fᵢᵖ` carries it to the straight path to `sᵢ x`, and if `⟨x, hᵢ⟩ = -p ≤ 0`, then `eᵢᵖ` does.

For a root datum with a base, `TauCeti.PLPath.normalCrystal` is the corresponding normal crystal, on
the paths all of whose images under the root operators have integral minimal heights.

## Main definitions

* `TauCeti.KashiwaraCrystal.path`: the crystal of paths with endpoint in the weight lattice.

## Main results

* `TauCeti.KashiwaraCrystal.isSeminormal_path`: the crystal of paths is seminormal.
* `TauCeti.KashiwaraCrystal.path_wt_mul`, `TauCeti.KashiwaraCrystal.path_ε_mul`,
  `TauCeti.KashiwaraCrystal.path_φ_mul`: the weight and the string functions of a concatenation are
  those of the tensor product.
* `TauCeti.KashiwaraCrystal.path_e_mul`, `TauCeti.KashiwaraCrystal.path_f_mul`: if the minimal
  heights of two paths differ by an integer, then `eᵢ` and `fᵢ` act on their concatenation by the
  tensor product rule.
* `TauCeti.KashiwaraCrystal.unattach_iterate_path_e`,
  `TauCeti.KashiwaraCrystal.unattach_iterate_path_f`: the powers of `eᵢ` and `fᵢ` are the powers of
  Littelmann's operators.
* `TauCeti.KashiwaraCrystal.iterate_path_f_latticeStraight`,
  `TauCeti.KashiwaraCrystal.iterate_path_e_latticeStraight`: whole strings through straight paths.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  §§1–2.
-/

public section

namespace TauCeti

open Module

open PLPath

/-- If `f (r x)` is the integer `z`, then the minimal height for `f` of the straight path to `r x`
is `min(0, z)`. -/
theorem PLPath.minHeight_latticeStraight {X 𝕜 V : Type*} [AddCommGroup X] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] {r : X →+ V} {f : Dual 𝕜 V} {x : X}
    {z : ℤ} (hz : f (r x) = z) : (latticeStraight 𝕜 r x).val.minHeight f = ((min 0 z : ℤ) : 𝕜) := by
  simp [hz]

namespace KashiwaraCrystal

variable {ι X Y 𝕜 V : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {r : X →+ V} {F : ι → Dual 𝕜 V}

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
private theorem apply_root_eq_two (hF : ∀ i x, F i (r x) = (D.pairing x (D.coroot i) : 𝕜)) (i : ι) :
    F i (r (D.root i)) = 2 := by
  rw [hF, D.pairing_root_coroot_self, Int.cast_ofNat]

omit [IsStrictOrderedRing 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] in
/-- If `v` is the vector of the weight `x`, then `Fᵢ v` is the pairing of `x` with `hᵢ`. -/
private theorem apply_eq_pairing (hF : ∀ i x, F i (r x) = (D.pairing x (D.coroot i) : 𝕜)) {i : ι}
    {x : X} {v : V} (h : r x = v) : F i v = (D.pairing x (D.coroot i) : 𝕜) := by
  rw [← h, hF]

/-- The **crystal of piecewise linear paths** over a Cartan datum, on the paths with endpoint in the
weight lattice, with Littelmann's root operators. -/
noncomputable def path (hr : Function.Injective r)
    (hF : ∀ i x, F i (r x) = (D.pairing x (D.coroot i) : 𝕜)) :
    KashiwaraCrystal D (integralEndpointPaths 𝕜 r) where
  wt π := (mem_integralEndpointPaths.1 π.property).choose
  e i := Set.optionRestrict _ _ (raise (F i) (r (D.root i))) fun π π' h hπ => by
    obtain ⟨x, hx⟩ := mem_integralEndpointPaths.1 hπ
    exact mem_integralEndpointPaths.2 ⟨x + D.root i, by
      rw [endpoint_of_raise_eq_some h, map_add, hx]⟩
  f i := Set.optionRestrict _ _ (lower (F i) (r (D.root i))) fun π π' h hπ => by
    obtain ⟨x, hx⟩ := mem_integralEndpointPaths.1 hπ
    exact mem_integralEndpointPaths.2 ⟨x - D.root i, by
      rw [endpoint_of_lower_eq_some h, map_sub, hx]⟩
  ε i π := (⌊-π.val.minHeight (F i)⌋ : ℤ)
  φ i π := (⌊F i π.val.endpoint - π.val.minHeight (F i)⌋ : ℤ)
  φ_eq_ε_add i π := by
    rw [apply_eq_pairing hF (mem_integralEndpointPaths.1 π.property).choose_spec, sub_eq_neg_add,
      Int.floor_add_intCast, WithBot.coe_add]
  f_eq_some_iff {i π π'} := by
    rw [Set.optionRestrict_eq_some_iff, Set.optionRestrict_eq_some_iff,
      lower_eq_some_iff (apply_root_eq_two hF i)]
  wt_of_e_eq_some {i π π'} h := by
    have h := Set.optionRestrict_eq_some_iff.1 h
    exact hr (by rw [map_add, (mem_integralEndpointPaths.1 π.property).choose_spec,
      (mem_integralEndpointPaths.1 π'.property).choose_spec, endpoint_of_raise_eq_some h])
  ε_of_e_eq_some {i π π'} h := by
    have h := Set.optionRestrict_eq_some_iff.1 h
    rw [minHeight_of_raise_eq_some (apply_root_eq_two hF i) h, neg_add', Int.floor_sub_one,
      ← WithBot.coe_one, ← WithBot.coe_add, sub_add_cancel]
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

section Path

variable {hr : Function.Injective r} {hF : ∀ i x, F i (r x) = (D.pairing x (D.coroot i) : 𝕜)}
  {i : ι} {π π' : integralEndpointPaths 𝕜 r}

/-- The weight of a path is its endpoint. -/
@[simp]
theorem apply_path_wt : r ((path hr hF).wt π) = π.val.endpoint :=
  (mem_integralEndpointPaths.1 π.property).choose_spec

/-- `x` is the weight of a path exactly when the path ends at `x`. -/
theorem path_wt_eq_iff {x : X} : (path hr hF).wt π = x ↔ π.val.endpoint = r x := by
  rw [← hr.eq_iff, apply_path_wt]

/-- `εᵢ` of a path is the integer part of `-h`, for `h` its minimal height. -/
theorem path_ε : (path hr hF).ε i π = (⌊-π.val.minHeight (F i)⌋ : ℤ) := (rfl)

/-- `φᵢ` of a path is the integer part of the height of its endpoint above its minimal height. -/
theorem path_φ :
    (path hr hF).φ i π = (⌊F i π.val.endpoint - π.val.minHeight (F i)⌋ : ℤ) := (rfl)

/-- The constant path has weight `0`. -/
@[simp]
theorem path_wt_one : (path hr hF).wt 1 = 0 :=
  path_wt_eq_iff.2 (by simp)

/-- `εᵢ` of the constant path is `0`. -/
@[simp]
theorem path_ε_one : (path hr hF).ε i 1 = 0 := by
  simp [path_ε]

/-- `φᵢ` of the constant path is `0`. -/
@[simp]
theorem path_φ_one : (path hr hF).φ i 1 = 0 := by
  simp [path_φ]

@[simp]
theorem path_e_eq_some_iff :
    (path hr hF).e i π = some π' ↔ raise (F i) (r (D.root i)) π.val = some π'.val :=
  Set.optionRestrict_eq_some_iff

@[simp]
theorem path_f_eq_some_iff :
    (path hr hF).f i π = some π' ↔ lower (F i) (r (D.root i)) π.val = some π'.val :=
  Set.optionRestrict_eq_some_iff

@[simp]
theorem path_e_eq_none_iff :
    (path hr hF).e i π = none ↔ raise (F i) (r (D.root i)) π.val = none :=
  Set.optionRestrict_eq_none_iff

@[simp]
theorem path_f_eq_none_iff :
    (path hr hF).f i π = none ↔ lower (F i) (r (D.root i)) π.val = none :=
  Set.optionRestrict_eq_none_iff

/-- Forgetting that the endpoint is in the weight lattice turns `eᵢ` into the raising operator. -/
@[simp]
theorem unattach_path_e :
    ((path hr hF).e i π).unattach = raise (F i) (r (D.root i)) π.val :=
  Set.unattach_optionRestrict _

/-- Forgetting that the endpoint is in the weight lattice turns `fᵢ` into the lowering operator. -/
@[simp]
theorem unattach_path_f :
    ((path hr hF).f i π).unattach = lower (F i) (r (D.root i)) π.val :=
  Set.unattach_optionRestrict _

/-- Forgetting that endpoints are in the image of `r` turns the powers of `eᵢ` into the powers of
the raising operator. -/
@[simp]
theorem unattach_iterate_path_e (n : ℕ) :
    (Option.iterate ((path hr hF).e i) n π).unattach =
      raiseIter (F i) (r (D.root i)) n π.val := by
  rw [raiseIter_def]
  exact (Option.iterate_apply_eq_map (ψ := Subtype.val) (fun σ : integralEndpointPaths 𝕜 r =>
    (unattach_path_e (hr := hr) (hF := hF) (i := i) (π := σ)).symm) n π).symm

/-- Forgetting that endpoints are in the image of `r` turns the powers of `fᵢ` into the powers of
the lowering operator. -/
@[simp]
theorem unattach_iterate_path_f (n : ℕ) :
    (Option.iterate ((path hr hF).f i) n π).unattach =
      lowerIter (F i) (r (D.root i)) n π.val := by
  rw [lowerIter_def]
  exact (Option.iterate_apply_eq_map (ψ := Subtype.val) (fun σ : integralEndpointPaths 𝕜 r =>
    (unattach_path_f (hr := hr) (hF := hF) (i := i) (π := σ)).symm) n π).symm

variable (hr hF) in
/-- **The crystal of paths is seminormal.** -/
theorem isSeminormal_path : (path hr hF).IsSeminormal := by
  have key {a : 𝕜} (ha : 0 ≤ a) : (0 : WithBot ℤ) ≤ (⌊a⌋ : ℤ) ∧
      (a < 1 ↔ ((⌊a⌋ : ℤ) : WithBot ℤ) = 0) := by
    have h := Int.floor_nonneg.2 ha
    refine ⟨by exact_mod_cast h, ?_⟩
    rw [← Int.cast_one, ← Int.floor_lt, ← WithBot.coe_zero, WithBot.coe_inj]
    omega
  refine isSeminormal_iff.2 fun i π => ?_
  have hε := key (neg_nonneg.2 (minHeight_nonpos (f := F i) π.val))
  have hφ := key (sub_nonneg.2 (minHeight_le_apply_endpoint (f := F i) π.val))
  rw [path_e_eq_none_iff, path_f_eq_none_iff, raise_eq_none_iff, lower_eq_none_iff, path_ε, path_φ]
  exact ⟨hε.1, by rw [← hε.2, neg_lt], hφ⟩

/-! ### Concatenation -/

/-- The weight of a concatenation is that of the tensor product. -/
@[simp]
theorem path_wt_mul :
    (path hr hF).wt (π * π') = ((path hr hF).tensor (path hr hF)).wt (π, π') := by
  rw [path_wt_eq_iff, tensor_wt, map_add, apply_path_wt, apply_path_wt, Submonoid.coe_mul,
    endpoint_mul]

/-- The function `εᵢ` of a concatenation is that of the tensor product. -/
@[simp]
theorem path_ε_mul :
    (path hr hF).ε i (π * π') = ((path hr hF).tensor (path hr hF)).ε i (π, π') := by
  simp only [tensor_ε, path_ε, Submonoid.coe_mul, minHeight_mul,
    apply_eq_pairing hF (apply_path_wt (hr := hr) (hF := hF)), Int.floor_neg_min_intCast_add,
    sub_eq_add_neg, WithBot.coe_max, WithBot.coe_add]

/-- The function `φᵢ` of a concatenation is that of the tensor product. -/
@[simp]
theorem path_φ_mul :
    (path hr hF).φ i (π * π') = ((path hr hF).tensor (path hr hF)).φ i (π, π') := by
  rw [KashiwaraCrystal.φ_eq_ε_add, KashiwaraCrystal.φ_eq_ε_add, path_ε_mul, path_wt_mul]

/-- If the minimal heights of `π` and `π'` differ by an integer, then so do the length of the
lowering string of `π` and that of the raising string of `π'`, as heights. -/
private theorem exists_gap
    (h : ∃ n : ℤ, π'.val.minHeight (F i) - π.val.minHeight (F i) = (n : 𝕜)) :
    ∃ n : ℤ, F i π.val.endpoint - π.val.minHeight (F i) + π'.val.minHeight (F i) = (n : 𝕜) ∧
      (path hr hF).φ i π = (path hr hF).ε i π' + (n : ℤ) := by
  obtain ⟨n, hn⟩ := h
  have key : F i π.val.endpoint - π.val.minHeight (F i) + π'.val.minHeight (F i) =
      ((D.pairing ((path hr hF).wt π) (D.coroot i) + n : ℤ) : 𝕜) := by
    rw [apply_eq_pairing hF (apply_path_wt (hr := hr) (hF := hF)), Int.cast_add, ← hn]
    ring
  refine ⟨_, key, ?_⟩
  rw [path_φ, path_ε, ← WithBot.coe_add, ← Int.floor_add_intCast, ← key]
  congr 2
  ring

/-- **The tensor product rule for lowering a concatenation**, when the minimal heights of the two
paths differ by an integer. -/
theorem path_f_mul (h : ∃ n : ℤ, π'.val.minHeight (F i) - π.val.minHeight (F i) = (n : 𝕜)) :
    (path hr hF).f i (π * π') =
      (((path hr hF).tensor (path hr hF)).f i (π, π')).map fun x => x.1 * x.2 := by
  obtain ⟨n, hn, hφ⟩ := exists_gap (hr := hr) (hF := hF) h
  have hiff : (path hr hF).ε i π' < (path hr hF).φ i π ↔
      -π'.val.minHeight (F i) < F i π.val.endpoint - π.val.minHeight (F i) := by
    have hn0 : (0 : 𝕜) < n ↔ 0 < n := Int.cast_pos
    simp only [hφ, path_ε, ← WithBot.coe_add, WithBot.coe_lt_coe]
    constructor <;> intro hlt
    · linarith [hn0.2 (by omega)]
    · have := hn0.1 (by linarith)
      omega
  refine Option.map_injective Subtype.val_injective ?_
  rw [← Option.unattach, ← Option.unattach, unattach_path_f, Submonoid.coe_mul, lower_mul ⟨n, hn⟩,
    tensor_f]
  simp only [hiff, ← unattach_path_f (hr := hr) (hF := hF)]
  split_ifs
  · cases (path hr hF).f i π <;> simp
  · cases (path hr hF).f i π' <;> simp

/-- **The tensor product rule for raising a concatenation**, when the minimal heights of the two
paths differ by an integer. -/
theorem path_e_mul (h : ∃ n : ℤ, π'.val.minHeight (F i) - π.val.minHeight (F i) = (n : 𝕜)) :
    (path hr hF).e i (π * π') =
      (((path hr hF).tensor (path hr hF)).e i (π, π')).map fun x => x.1 * x.2 := by
  obtain ⟨n, hn, hφ⟩ := exists_gap (hr := hr) (hF := hF) h
  have hiff : (path hr hF).ε i π' ≤ (path hr hF).φ i π ↔
      -π'.val.minHeight (F i) ≤ F i π.val.endpoint - π.val.minHeight (F i) := by
    have hn0 : (0 : 𝕜) ≤ n ↔ 0 ≤ n := Int.cast_nonneg_iff
    simp only [hφ, path_ε, ← WithBot.coe_add, WithBot.coe_le_coe]
    constructor <;> intro hle
    · linarith [hn0.2 (by omega)]
    · have := hn0.1 (by linarith)
      omega
  refine Option.map_injective Subtype.val_injective ?_
  rw [← Option.unattach, ← Option.unattach, unattach_path_e, Submonoid.coe_mul, raise_mul ⟨n, hn⟩,
    tensor_e]
  simp only [hiff, ← unattach_path_e (hr := hr) (hF := hF)]
  split_ifs
  · cases (path hr hF).e i π <;> simp
  · cases (path hr hF).e i π' <;> simp

/-! ### Straight paths -/

/-- The straight path to `x` has weight `x`. -/
@[simp]
theorem path_wt_latticeStraight (x : X) : (path hr hF).wt (latticeStraight 𝕜 r x) = x :=
  path_wt_eq_iff.2 (by simp)

/-- `εᵢ` of the straight path to `x` is `max(0, -⟨x, hᵢ⟩)`. -/
@[simp]
theorem path_ε_latticeStraight (x : X) :
    (path hr hF).ε i (latticeStraight 𝕜 r x) = (max 0 (-D.pairing x (D.coroot i)) : ℤ) := by
  rw [path_ε, minHeight_latticeStraight (hF i x), ← Int.cast_neg, Int.floor_intCast]
  congr 1
  omega

/-- `φᵢ` of the straight path to `x` is `max(0, ⟨x, hᵢ⟩)`. -/
@[simp]
theorem path_φ_latticeStraight (x : X) :
    (path hr hF).φ i (latticeStraight 𝕜 r x) = (max 0 (D.pairing x (D.coroot i)) : ℤ) := by
  rw [KashiwaraCrystal.φ_eq_ε_add, path_ε_latticeStraight, path_wt_latticeStraight,
    ← WithBot.coe_add]
  congr 1
  omega

/-- **Whole strings through straight paths, lowering operators**: if `⟨x, hᵢ⟩ = p` is a natural
number, then `fᵢᵖ` carries the straight path to `x` to the straight path to `sᵢ x`. -/
theorem iterate_path_f_latticeStraight {x : X} {p : ℕ} (hp : D.pairing x (D.coroot i) = p) :
    Option.iterate ((path hr hF).f i) p (latticeStraight 𝕜 r x) =
      some (latticeStraight 𝕜 r (D.reflection i x)) := by
  refine Option.map_injective Subtype.val_injective ?_
  rw [← Option.unattach, unattach_iterate_path_f, val_latticeStraight,
    lowerIter_straight_of_eq_natCast (apply_root_eq_two hF i) (by simp [hF, hp])]
  simp [CartanDatum.reflection_apply, hp, Nat.cast_smul_eq_nsmul]

/-- **Whole strings through straight paths, raising operators**: if `⟨x, hᵢ⟩ = -p` for a natural
number `p`, then `eᵢᵖ` carries the straight path to `x` to the straight path to `sᵢ x`. -/
theorem iterate_path_e_latticeStraight {x : X} {p : ℕ} (hp : D.pairing x (D.coroot i) = -p) :
    Option.iterate ((path hr hF).e i) p (latticeStraight 𝕜 r x) =
      some (latticeStraight 𝕜 r (D.reflection i x)) := by
  refine (path hr hF).iterate_e_eq_some_iff.2 ?_
  rw [iterate_path_f_latticeStraight (by rw [D.pairing_reflection_coroot_self, hp, neg_neg]),
    D.reflection_reflection]

end Path

end KashiwaraCrystal

end TauCeti
