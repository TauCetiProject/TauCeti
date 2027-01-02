/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Contraction
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RepresentationTheory.Invariants

/-!
# The averaging contraction of the inhomogeneous cochains of a finite group

Let `G` be a finite group whose order is invertible in the commutative ring `k`, and let `A` be a
`k`-linear representation of `G`. Averaging an `(n + 1)`-cochain over its last argument,
$$(hf)(g_1, \dots, g_n) = \frac{1}{|G|} \sum_{g \in G} f(g_1, \dots, g_n, g),$$
is a contracting homotopy of the complex of inhomogeneous cochains `inhomogeneousCochains A`
in positive degrees, in Mathlib's convention for the differential
`inhomogeneousCochains.d`, whose first face is `g_0 • f(g_1, …, g_n)`. In degree `0` the same
operator recovers the averaging projection `Representation.averageMap` onto the invariants.

Precisely, with the sign `(-1)^(n+1)` on the component of degree `n + 1 → n`, the identity of
`inhomogeneousCochains A` is homotopic to the chain map that is `Representation.averageMap` in
degree `0` and zero in positive degrees, the projection onto the invariants placed in degree `0`.
In particular every positive-degree cocycle has an explicit primitive, `(-1)^(n+1)` times its
average over the last argument. Both are assembled from the two identities of the average with
the differential by `TauCeti.groupCohomology.homotopyOfDCompEq` and
`TauCeti.inhomogeneousCochains.d_smul_of_d_comp_eq`. The vanishing of positive-degree cohomology
that this implies is `groupCohomology.subsingleton_of_isUnit_natCard`, proved there by
corestriction. The chain-level contraction, rather than the vanishing alone, is what a comparison
of cochain complexes built from finite-group actions with their invariants uses.

The last argument is used because the last face of the differential, `f(g_0, …, g_{n-1})`, does
not involve the action, while the translation `g ↦ g_n g` absorbs the face that multiplies `g_n`
into the averaged variable.

## Main declarations

* `TauCeti.inhomogeneousCochains.averageLast`: the average of an `(n + 1)`-cochain over its last
  argument.
* `TauCeti.inhomogeneousCochains.d_comp_averageLast`: `h ∘ d = d ∘ h + (-1)^n` on
  `(n + 1)`-cochains.
* `TauCeti.inhomogeneousCochains.d_zero_comp_averageLast`: `h ∘ d = averageMap - 1` on
  `0`-cochains.
* `TauCeti.inhomogeneousCochains.d_smul_averageLast_of_d_eq_zero`: the explicit primitive of a
  positive-degree cocycle.
* `TauCeti.groupCohomology.exists_sub_eq_of_isCocycle₁_of_mem`: a one-cocycle of a finite group
  with invertible order is a coboundary whose primitive lies in any submodule containing the
  values of the cocycle.
* `TauCeti.groupCohomology.averageCochainMap`: the averaging projection in degree `0`, as an
  endomorphism of `inhomogeneousCochains A`.
* `TauCeti.groupCohomology.averagingHomotopy`: the homotopy from the identity of
  `inhomogeneousCochains A` to `TauCeti.groupCohomology.averageCochainMap A`.

## References

* K. S. Brown, *Cohomology of groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Sections 9 and 10, for the vanishing of positive-degree cohomology of a finite
  group whose order is invertible on the coefficients.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.inhomogeneousCochains

open _root_.inhomogeneousCochains

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] [Invertible (Fintype.card G : k)]
variable (A : Rep k G)

/-- The average `x ↦ ⅟|G| • ∑ g, f (Fin.snoc x g)` of an `(n + 1)`-cochain `f` over its last
argument, an `n`-cochain. -/
def averageLast (n : ℕ) :
    ModuleCat.of k ((Fin (n + 1) → G) → A) ⟶ ModuleCat.of k ((Fin n → G) → A) :=
  ModuleCat.ofHom
  { toFun f x := ⅟(Fintype.card G : k) • ∑ g : G, f (Fin.snoc x g)
    map_add' f f' := by
      ext
      simp [Finset.sum_add_distrib]
    map_smul' r f := by
      ext
      simp [Finset.smul_sum, smul_comm r] }

/-- The value of the average over the last argument. -/
@[simp]
theorem averageLast_hom_apply (n : ℕ) (f : ModuleCat.of k ((Fin (n + 1) → G) → A))
    (x : Fin n → G) :
    (averageLast A n).hom f x = ⅟(Fintype.card G : k) • ∑ g : G, f (Fin.snoc x g) :=
  (rfl)

/-- **Averaging over the last argument is a homotopy relation with the differential.** On
`(n + 1)`-cochains, `h ∘ d = d ∘ h + (-1)^n`. -/
theorem d_comp_averageLast (n : ℕ) :
    d A (n + 1) ≫ averageLast A (n + 1) = averageLast A n ≫ d A n + (-1 : k) ^ n • 𝟙 _ := by
  ext f y
  -- Evaluate both sides at `f` and `y`: the right side becomes
  -- `ρ(y_0) (h f (tail y)) + ∑ j, (-1)^(j+1) • h f (contractNth j y) + (-1)^n • f y`.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, ModuleCat.hom_smul,
    LinearMap.add_apply, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, d_hom_apply,
    Pi.add_apply, Pi.smul_apply]
  -- Unfold `h` and split the last two faces of `d f` evaluated at `Fin.snoc y g`. The other
  -- contractions commute with appending `g`; contracting the last two entries gives
  -- `f (Fin.snoc (init y) (y_n * g))`; the last face drops `g` and gives `f y`.
  simp only [averageLast, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, d_hom_apply,
    Fin.snoc_apply_zero,
    Fin.sum_univ_castSucc (n := n + 1), Fin.sum_univ_castSucc (n := n),
    Fin.contractNth_castSucc_castSucc_snoc,
    Fin.contractNth_castSucc_last_snoc, Fin.contractNth_last, Fin.init_snoc]
  -- The differential drops the first argument as `fun i => _ i.succ`, which is `Fin.tail`.
  have htail (g : G) : (fun i => (Fin.snoc y g : Fin (n + 2) → G) i.succ) =
      Fin.snoc (fun i => y i.succ) g :=
    Fin.tail_snoc y g
  have hlast : ∑ g, f (Fin.snoc (Fin.init y) (y (Fin.last n) * g)) =
      ∑ g, f (Fin.snoc (Fin.init y) g) :=
    Equiv.sum_comp (Equiv.mulLeft (y (Fin.last n))) fun g => f (Fin.snoc (Fin.init y) g)
  -- Distribute the sum over `G` across the faces and pull it past the action and the signs. The
  -- translation `hlast` absorbs `y_n` into the averaged variable, and the constant last face sums
  -- to `|G| • f y`. Both sides now match except for `⅟|G| • (-1)^(n+2) • |G| • f y` on the left.
  simp only [htail, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, hlast,
    Finset.sum_comm (γ := G), Finset.sum_const, Finset.card_univ, Fin.val_castSucc, Fin.val_last,
    smul_add, map_smul]
  -- Cancel `⅟|G|` against `|G|` and put the remaining scalars in a common position.
  have hc : ⅟(Fintype.card G : k) * ((-1) ^ (n + 1 + 1) * (Fintype.card G : k)) = (-1) ^ n := by
    rw [mul_left_comm, invOf_mul_self, mul_one]
    ring
  simp only [Finset.smul_sum, smul_smul, ← Nat.cast_smul_eq_nsmul k (Fintype.card G), hc,
    mul_comm (⅟(Fintype.card G : k))]
  abel

/-- **Averaging over the last argument of a coboundary of degree one.** On `0`-cochains,
`h ∘ d` is the averaging projection minus the identity. -/
theorem d_zero_comp_averageLast :
    d A 0 ≫ averageLast A 0 = ModuleCat.ofHom (A.ρ.averageMap.compLeft (Fin 0 → G)) - 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun y => ?_)
  have hy (z : Fin 0 → G) : z = y := Subsingleton.elim z y
  -- The sum of the constant `f y` over `G` is `|G| • f y`, which `⅟|G|` cancels.
  have hc : ⅟(Fintype.card G : k) • (Fintype.card G • f y) = f y := by
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]
  simp [averageLast, d_hom_apply, -Representation.averageMap, Representation.averageMap_apply, hy,
    Fin.snoc_zero, ← sub_eq_add_neg, Finset.sum_sub_distrib, smul_sub, hc]

/-- **The explicit primitive of a positive-degree cocycle.** An `(n + 1)`-cocycle `f` is the
coboundary of `(-1)^(n+1)` times its average over the last argument. -/
theorem d_smul_averageLast_of_d_eq_zero {n : ℕ} {f : ModuleCat.of k ((Fin (n + 1) → G) → A)}
    (hf : (d A (n + 1)).hom f = 0) :
    (d A n).hom ((-1 : k) ^ (n + 1) • (averageLast A n).hom f) = f :=
  d_smul_of_d_comp_eq (d_comp_averageLast A n) hf

end TauCeti.inhomogeneousCochains

namespace TauCeti.groupCohomology

open _root_.groupCohomology _root_.inhomogeneousCochains TauCeti.inhomogeneousCochains

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] [Invertible (Fintype.card G : k)]
variable (A : Rep k G)

/-- The averaging projection onto the invariants placed in degree `0`, as an endomorphism of the
complex of inhomogeneous cochains: it is `Representation.averageMap` on `0`-cochains and zero in
positive degrees. -/
def averageCochainMap : inhomogeneousCochains A ⟶ inhomogeneousCochains A :=
  CochainComplex.ofDegreeZero _ (ModuleCat.ofHom (A.ρ.averageMap.compLeft (Fin 0 → G)))
    (comp_d_zero_eq_zero (d_comp_averageLast A) (d_zero_comp_averageLast A))

/-- In degree `0`, `TauCeti.groupCohomology.averageCochainMap` is the averaging projection. -/
@[simp]
theorem averageCochainMap_f_zero :
    (averageCochainMap A).f 0 = ModuleCat.ofHom (A.ρ.averageMap.compLeft (Fin 0 → G)) :=
  CochainComplex.ofDegreeZero_f_zero _

/-- In positive degrees, `TauCeti.groupCohomology.averageCochainMap` is zero. -/
@[simp]
theorem averageCochainMap_f_succ (n : ℕ) : (averageCochainMap A).f (n + 1) = 0 :=
  CochainComplex.ofDegreeZero_f_succ _ n

/-- **The averaging contraction.** The identity of the complex of inhomogeneous cochains is
homotopic to the averaging projection onto the invariants placed in degree `0`, through the
homotopy whose component from degree `n + 1` to degree `n` is `(-1)^(n+1)` times the average
over the last argument (`TauCeti.groupCohomology.averagingHomotopy_hom_succ`). -/
def averagingHomotopy : Homotopy (𝟙 (inhomogeneousCochains A)) (averageCochainMap A) :=
  homotopyOfDCompEq (d_comp_averageLast A) (d_zero_comp_averageLast A)

/-- The component of `TauCeti.groupCohomology.averagingHomotopy` from degree `n + 1` to degree
`n` is `(-1)^(n+1)` times the average over the last argument. -/
@[simp]
theorem averagingHomotopy_hom_succ (n : ℕ) :
    (averagingHomotopy A).hom (n + 1) n = (-1 : k) ^ (n + 1) • averageLast A n :=
  homotopyOfDCompEq_hom_succ (d_comp_averageLast A) (d_zero_comp_averageLast A) n

/-- A one-cocycle of a finite group whose order is invertible in the commutative coefficient
ring is a coboundary; moreover the primitive can be chosen in any submodule containing the
values of the cocycle. -/
theorem exists_sub_eq_of_isCocycle₁_of_mem {k G M : Type u} [CommRing k] [Group G] [Finite G]
    [AddCommGroup M] [Module k M] (ρ : Representation k G M)
    (hcard : IsUnit (Nat.card G : k)) (W : Submodule k M) {f : G → M}
    (hf : ∀ g h, f (g * h) = ρ g (f h) + f g) (hfW : ∀ g, f g ∈ W) :
    ∃ v ∈ W, ∀ g : G, ρ g v - v = f g := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let : Invertible (Fintype.card G : k) :=
    (by simpa [Nat.card_eq_fintype_card] using hcard : IsUnit (Fintype.card G : k)).invertible
  let A : Rep k G := Rep.of ρ
  let c₁ : (Fin 1 → G) → M := (cochainsIso₁ A).inv (fun g => f g)
  have hfmem : (fun g => f g) ∈ cocycles₁ A :=
    (mem_cocycles₁_iff (A := A) _).2 (by simpa [A] using hf)
  have hcoc : (d A 1).hom c₁ = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← inhomogeneousCochains.d_def,
      eq_d₁₂_comp_inv, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [show d₁₂ A (fun g => f g) = 0 from by simpa [cocycles₁] using hfmem, map_zero]
  let c₀ : (Fin 0 → G) → M := (-1 : k) ^ (0 + 1) • (averageLast A 0).hom c₁
  have hd0 : (d A 0).hom c₀ = c₁ :=
    TauCeti.inhomogeneousCochains.d_smul_averageLast_of_d_eq_zero A hcoc
  let v : M := c₀ (default : Fin 0 → G)
  have hc₁_apply : ∀ y : Fin 1 → G, c₁ y = f (y 0) := by
    intro y
    simp [c₁, cochainsIso₁]
  have hv_eq : v = - (⅟ (Fintype.card G : k) • ∑ x : G, f x) := by
    have hsnoc : ∀ x : G, c₁ (Fin.snoc (default : Fin 0 → G) x) = f x := by
      intro x
      rw [Fin.snoc_zero]
      simpa using hc₁_apply (fun _ : Fin 1 => x)
    have hval : c₀ (default : Fin 0 → G) =
        -(⅟ (Fintype.card G : k) • ∑ x : G, f x) := by
      change (-1 : k) ^ (0 + 1) • (averageLast A 0).hom c₁ (default : Fin 0 → G) = _
      rw [show (-1 : k) ^ (0 + 1) = -1 by norm_num, neg_one_smul]
      rw [TauCeti.inhomogeneousCochains.averageLast_hom_apply]
      simp [hsnoc]
    rw [show v = c₀ (default : Fin 0 → G) from rfl, hval]
  have hvW : v ∈ W := by
    rw [hv_eq]
    exact Submodule.neg_mem W (Submodule.smul_mem W _ (Submodule.sum_mem W fun x _ => hfW x))
  refine ⟨v, hvW, fun g => ?_⟩
  have h0 := congrFun hd0 (fun _ : Fin 1 => g)
  have hL : (d A 0).hom c₀ (fun _ : Fin 1 => g) = A.ρ g v - v := by
    have h1 : (fun _ : Fin 0 => g) = (default : Fin 0 → G) := Subsingleton.elim _ _
    have h2 : Fin.contractNth 0 (fun x1 x2 : G => x1 * x2)
        (fun _ : Fin 1 => g) = (default : Fin 0 → G) := Subsingleton.elim _ _
    simp [v, inhomogeneousCochains.d_hom_apply, h1, h2]
    abel
  calc
    ρ g v - v = A.ρ g v - v := by simp [A]
    _ = c₁ (fun _ : Fin 1 => g) := by rw [← hL]; exact h0
    _ = f g := hc₁_apply _

end TauCeti.groupCohomology
