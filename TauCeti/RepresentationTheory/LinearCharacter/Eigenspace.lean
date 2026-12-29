/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.Algebra.Exact.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.LinearCharacter.Extension

/-!
# Character eigensubmodules and character sums

Let `ρ` be a representation of a group `G` on a module `V` over a commutative ring `k`, and let
`χ : G →* kˣ` be a linear character. The **`χ`-eigensubmodule** of `ρ` is

`V^χ = {v ∈ V | ρ g v = χ(g) v for all g ∈ G}`,

here `Representation.charEigenspace ρ χ`, the intersection of the Mathlib eigenspaces
`Module.End.eigenspace (ρ g) (χ g)`. It needs neither a finite group nor any invertibility in `k`.
Since every value of `χ` is a unit, `V^χ` is the space of invariants of the twist of `ρ` by
`χ⁻¹`, Tau Ceti's `Representation.charTwist χ⁻¹ ρ`, and the trivial character gives Mathlib's
`Representation.invariants`.

For a finite group, the **character sum** of `χ` is the operator

`S_χ(v) = ∑_{g ∈ G} χ(g)⁻¹ ρ(g) v`,

here `Representation.charSum ρ χ`. It is unnormalised: it is the group sum `Representation.norm`
of the twist by `χ⁻¹`, and is defined whatever the order of `G`. Moving `ρ g` through the sum
rescales it by `χ(g)`, so `S_χ` takes values in `V^χ`, acts on `V^χ` as multiplication by `#G`, and
satisfies `S_χ ∘ S_χ = #G • S_χ`. When `#G` is a unit of `k`, its range is all of `V^χ`. A
consequence of the translation law is the identity `S_χ(u - ρ(φ⁻¹) u) = (1 - χ(φ)⁻¹) S_χ(u)`,
which turns the Euler factor `1 - Fr⁻¹` of a norm relation into the scalar `1 - χ(Fr)⁻¹`.

Intertwining maps carry `V^χ` into `W^χ` and commute with character sums, so `V ↦ V^χ` is a
functor (`Representation.IntertwiningMap.charEigenspaceMap`). It preserves injections, and when
`#G` is a unit of `k` it is exact: a preimage of a vector of `W^χ` is moved into `V^χ` by the
normalised character sum. Without this hypothesis exactness fails, already for the invariants of
the regular representation of a group of order `p` over `𝔽_p`.

Without any hypothesis on `G`, an eigenvector of `W^χ` killed by the next map of an exact sequence
`0 → V → W → U` lifts uniquely to `V^χ`, since an injective intertwining map reflects
eigenvectors. If moreover some `s ∈ G` acts trivially on the cokernel of `V → W`, that is,
`g ∘ σ(s) = g` for the map `g : W → U`, and `χ(s) - 1` acts injectively on `U`, for instance because
it is a unit, then every vector of `W^χ` is killed by `g`, so `V^χ → W^χ` is bijective. This is the
exact eigenclass lifting through a lattice of valuations on which a Galois group acts trivially.

These are the character components used in Euler system arguments, for instance for
`(L^× ⊗ O)^χ` with `Δ = Gal(L/ℚ)`, and the character sums producing the cyclotomic generators of
those components.

## Main definitions

* `Representation.charEigenspace ρ χ`: the `χ`-eigensubmodule `V^χ`.
* `Representation.IntertwiningMap.charEigenspaceMap f χ`: the restriction `V^χ → W^χ` of an
  intertwining map.
* `Representation.Equiv.charEigenspaceEquiv e χ`: the restriction `V^χ ≃ W^χ` of an equivalence
  of representations.
* `Representation.charEigenspaceEquivInv ρ χ`: the equivalence `V^χ ≃ V^{χ⁻¹}` given by an
  involution `w` with `w ρ(g) = ρ(g⁻¹) w`.
* `Representation.charEigenspaceConjEquiv ρ hα χ`: for an element `g` normalizing a subgroup `H`
  and acting on it by `α`, the equivalence `V^{χ ∘ α} ≃ V^χ` of eigensubmodules of `H` given
  by `ρ(g)`.
* `Representation.charSum ρ χ`: the character sum `v ↦ ∑ g, χ(g)⁻¹ ρ(g) v`.

## Main results

* `Representation.mem_charEigenspace_iff`: `v ∈ V^χ` iff `ρ g v = χ(g) v` for all `g`.
* `Representation.charEigenspace_eq_invariants_charTwist`: `V^χ` is the space of invariants of the
  twist of `ρ` by `χ⁻¹`; `Representation.charEigenspace_one`: the trivial character gives the
  invariants.
* `Representation.mem_charEigenspace_dual_iff`: a linear form `ψ` is a `χ`-eigenvector of the
  contragredient iff `ψ(ρ(g) v) = χ(g)⁻¹ ψ(v)`.
* `Representation.eq_zero_of_mem_charEigenspace_of_apply_eq_self`,
  `Representation.charEigenspace_eq_bot`: if `g` fixes a vector of `V^χ`, or acts trivially, and
  `χ(g) - 1` acts injectively on `V`, then that vector, or `V^χ`, is `0`.
* `Representation.eq_zero_of_mem_charEigenspace_of_forall_apply_eq_self`: if the elements `χ(g) - 1`
  generate the unit ideal of `k`, an invariant vector of `V^χ` is `0`.
* `Representation.existsUnique_mem_charEigenspace_apply_eq_of_ker_apply_eq_self`: if moreover the
  operators `ρ(g)` commute, the kernel of a linear map `f` consists of invariant vectors and
  `f (ρ(g) v) = χ(g) f(v)` for all `g`, then `f v` has a unique preimage in `V^χ`.
* `Representation.apply_eq_zero_of_mem_charEigenspace`: a linear map invariant under an element
  `g` with `χ(g) - 1` acting injectively on the target vanishes on `W^χ`.
* `Representation.lift_apply_of_mem_charEigenspace`: an element `x` of the monoid algebra acts
  on `V^χ` as the scalar `χ(x)`.
* `Representation.IntertwiningMap.apply_mem_charEigenspace_iff`: injective intertwining maps
  reflect eigenvectors.
* `Representation.IntertwiningMap.existsUnique_mem_charEigenspace_apply_eq`: exact eigenclass
  lifting, an eigenvector of `W` killed by the next map of an exact sequence `0 → V → W → U`
  lifts uniquely to an eigenvector of `V`.
* `Representation.IntertwiningMap.charEigenspaceMap_bijective`: if `f` is an injective
  intertwining map, `range f = ker g`, `g ∘ σ(s) = g` for some element `s`, and `χ(s) - 1` acts
  injectively on the target of `g`, then `f` is bijective on `χ`-eigensubmodules.
* `Representation.apply_mem_charEigenspace_of_forall_commute`: the eigensubmodule of the
  restriction along `ι : Δ →* G` is stable under the elements commuting with the image of `ι`.
* `Representation.apply_mem_charEigenspace_inv`: an operator `w` with `w ρ(g) = ρ(g⁻¹) w` for all
  `g` maps `V^χ` into `V^{χ⁻¹}`.
* `Representation.exists_mem_charEigenspace_of_apply_mem_span`: over a field, a nonzero vector
  spanning a `G`-stable line lies in `V^χ` for some linear character `χ`;
  `Representation.finrank_charEigenspace_of_span_singleton_eq_top`: on a line with character `ψ`,
  the `χ`-eigenspace has dimension `1` if `χ = ψ` and `0` otherwise.
* `Representation.IntertwiningMap.finrank_charEigenspace_eq_add`: over a field in which `#G` is
  invertible, `dim V^χ` is additive in short exact sequences with finite-dimensional middle term.
* `Representation.charSum_apply_mem`, `Representation.charSum_apply_of_mem`,
  `Representation.charSum_comp_charSum`: `S_χ` lands in `V^χ`, is `#G` on `V^χ`, and squares to
  `#G • S_χ`.
* `Representation.charSum_apply_eq_zero_of_mem_invariants`: over a domain, a nontrivial character
  sum kills invariant vectors.
* `Representation.charSum_apply_mem_of_forall_sub_mem`: over a domain, a nontrivial character sum
  of `v` lies in every submodule containing all the differences `ρ(g) v - v`.
* `Representation.charSum_self_apply`, `Representation.charSum_sub_self_inv_apply`: the translation
  law and the Euler-factor identity.
* `Representation.IntertwiningMap.map_charSum`: intertwining maps commute with character sums.
* `Representation.range_charSum`: when `#G` is a unit, the range of `S_χ` is `V^χ`.
* `Representation.IntertwiningMap.charEigenspaceMap_surjective` and
  `Representation.IntertwiningMap.exact_charEigenspaceMap`: when `#G` is a unit, `V ↦ V^χ`
  preserves surjections and exact sequences.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147 (2000), Chapter I, §6.2,
  Definition 6.2, and Chapter III, §2.2, display (4), and the proof of Theorem 2.3, display (6).
* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and
  Nahm's conjecture*, arXiv:1712.04887v3 (2021), Lemma 3.5, p. 20, for the exact eigenclass
  lifting.
-/

public section

namespace Representation

open Module

variable {k G V W U : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup U] [Module k U]

section Monoid

variable [Monoid G] (ρ : Representation k G V) {σ : Representation k G W}
  {τ : Representation k G U} (χ : G →* kˣ)

/-- **The `χ`-eigensubmodule** `V^χ = {v | ρ g v = χ(g) v for all g}` of a representation `ρ`,
for a linear character `χ : G →* kˣ`: the intersection of the eigenspaces of the operators
`ρ g` for the eigenvalues `χ g`. -/
def charEigenspace : Submodule k V :=
  ⨅ g, End.eigenspace (ρ g) (χ g : k)

/-- The `χ`-eigensubmodule is the intersection of the eigenspaces `Eig(ρ g, χ g)`. -/
theorem charEigenspace_def : ρ.charEigenspace χ = ⨅ g, End.eigenspace (ρ g) (χ g : k) :=
  (rfl)

/-- A vector lies in the `χ`-eigensubmodule exactly when every `ρ g` acts on it by `χ g`. -/
@[simp]
theorem mem_charEigenspace_iff {v : V} :
    v ∈ ρ.charEigenspace χ ↔ ∀ g, ρ g v = (χ g : k) • v := by
  simp only [charEigenspace, Submodule.mem_iInf, End.mem_eigenspace_iff]

/-- The `χ`-eigensubmodule is the intersection of the kernels of the operators `ρ g - χ(g)`. -/
theorem charEigenspace_eq_iInf_ker :
    ρ.charEigenspace χ = ⨅ g, LinearMap.ker (ρ g - (χ g : k) • 1) := by
  simp only [charEigenspace, End.eigenspace_def]

/-- A vector lies in the `χ`-eigensubmodule exactly when `χ(g)⁻¹ ρ(g)` fixes it for every `g`. -/
theorem mem_charEigenspace_iff_inv_smul {v : V} :
    v ∈ ρ.charEigenspace χ ↔ ∀ g, (((χ g)⁻¹ : kˣ) : k) • ρ g v = v := by
  rw [mem_charEigenspace_iff]
  refine forall_congr' fun g => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, smul_smul, Units.inv_mul, one_smul]
  · conv_rhs => rw [← h]
    rw [smul_smul, Units.mul_inv, one_smul]

/-- **An eigenvector fixed by an element with nontrivial character vanishes**: if `ρ g` fixes a
vector `v` of `V^χ` and multiplication by `χ(g) - 1` is injective on `V`, then `v = 0`. For a sign
character, `χ(g) = -1`, the injectivity holds as soon as `2` is a unit of `k`. -/
theorem eq_zero_of_mem_charEigenspace_of_apply_eq_self {g : G}
    (hinj : Function.Injective fun v : V => ((χ g : k) - 1) • v) {v : V}
    (hv : v ∈ ρ.charEigenspace χ) (hgv : ρ g v = v) : v = 0 := by
  refine hinj ?_
  have := (ρ.mem_charEigenspace_iff χ).1 hv g
  simp only [sub_smul, one_smul, smul_zero, ← this, hgv, sub_self]

/-- **A trivially acting element with nontrivial character kills the eigensubmodule.** If `ρ g`
is the identity and multiplication by `χ(g) - 1` is injective on `V`, then `V^χ = 0`. Injectivity
on `V` itself is needed, not just `χ(g) ≠ 1`: the trivial action of a group of order two on
`ℤ/2` has `V^χ = V` for the sign character `χ` with values in `ℤ`. -/
theorem charEigenspace_eq_bot {g : G} (hg : ∀ v, ρ g v = v)
    (hinj : Function.Injective fun v : V => ((χ g : k) - 1) • v) :
    ρ.charEigenspace χ = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun v hv => ρ.eq_zero_of_mem_charEigenspace_of_apply_eq_self χ hinj hv
    (hg v)

/-- **Invariant vectors in an eigensubmodule for a character far from trivial.** If the elements
`χ(g) - 1` generate the unit ideal of `k`, an invariant vector of `V^χ` is zero: it is killed by
every `χ(g) - 1`. This does not need a single `g` with `χ(g) - 1` invertible. Invariance is stated
elementwise because `G` is only a monoid here, while `Representation.invariants` needs a group. -/
theorem eq_zero_of_mem_charEigenspace_of_forall_apply_eq_self
    (hχ : Ideal.span (Set.range fun g => (χ g : k) - 1) = ⊤) {v : V}
    (hv : v ∈ ρ.charEigenspace χ) (hinv : ∀ g, ρ g v = v) : v = 0 := by
  have h : Ideal.span (Set.range fun g => (χ g : k) - 1) ≤ LinearMap.ker (.toSpanSingleton k V v) :=
    Ideal.span_le.2 <| Set.range_subset_iff.2 fun g => by
      simp [sub_smul, ← (ρ.mem_charEigenspace_iff χ).1 hv g, hinv g]
  simpa using h (hχ ▸ Submodule.mem_top : (1 : k) ∈ _)

/-- **Lifting eigenvectors modulo invariants.** Let the operators `ρ g` commute with each other, let
the elements `χ(g) - 1` generate the unit ideal of `k`, and let `f` be a linear map whose kernel
consists of invariant vectors. If `f (ρ g v) = χ(g) f(v)` for every `g`, there is a unique `w ∈ V^χ`
with `f w = f v`.

If `∑ c_g (χ(g) - 1) = 1`, then `w = ∑ c_g (ρ(g) v - v)`. The order of `G` need not be invertible in
`k`, and `G` need not be finite. -/
theorem existsUnique_mem_charEigenspace_apply_eq_of_ker_apply_eq_self
    (hχ : Ideal.span (Set.range fun g => (χ g : k) - 1) = ⊤)
    (hρ : ∀ g h, Commute (ρ g) (ρ h)) {f : V →ₗ[k] W} (hf : ∀ v, f v = 0 → ∀ g, ρ g v = v)
    {v : V} (hv : ∀ g, f (ρ g v) = (χ g : k) • f v) :
    ∃! w, w ∈ ρ.charEigenspace χ ∧ f w = f v := by
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1
    (hχ ▸ Submodule.mem_top : (1 : k) ∈ Ideal.span (Set.range fun g => (χ g : k) - 1))
  refine existsUnique_of_exists_of_unique ⟨c.sum fun g a => a • (ρ g v - v), ?_, ?_⟩
    fun w w' hw hw' => sub_eq_zero.1 <| ρ.eq_zero_of_mem_charEigenspace_of_forall_apply_eq_self χ
      hχ (sub_mem hw.1 hw'.1) (hf _ (by rw [map_sub, hw.2, hw'.2, sub_self]))
  · refine (ρ.mem_charEigenspace_iff χ).2 fun h => ?_
    simp only [Finsupp.sum, map_sum, Finset.smul_sum, map_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hd := hf (ρ h v - (χ h : k) • v) (by rw [map_sub, hv, map_smul, sub_self]) g
    have hgh : ρ h (ρ g v) = ρ g (ρ h v) := congr($(hρ h g) v)
    rw [map_sub, map_smul, ← hgh] at hd
    rw [map_sub, smul_comm (χ h : k)]
    congr 1
    rw [smul_sub, ← sub_eq_zero, ← sub_eq_zero.2 hd]
    abel
  · simp only [Finsupp.sum, map_sum, map_smul, map_sub, hv]
    conv_rhs => rw [← one_smul k (f v), ← hc, Finsupp.sum, Finset.sum_smul]
    simp only [mul_smul, sub_smul, one_smul]

/-- **A linear map invariant under an element with nontrivial character kills eigenvectors.** If
`f ∘ σ(g) = f` and multiplication by `χ(g) - 1` is injective on `U`, for instance because
`χ(g) - 1` is a unit of `k`, then `f` vanishes on `W^χ`: for `w ∈ W^χ`,
`f w = f (σ g w) = χ(g) f w`. The target `U` carries no action; typically `f` is a quotient map
onto a module on which `g` acts trivially. Injectivity is needed on `U`, where the vanishing
happens, and not on `W`. -/
theorem apply_eq_zero_of_mem_charEigenspace {g : G} {f : W →ₗ[k] U} (hf : f ∘ₗ σ g = f)
    (hinj : Function.Injective fun u : U => ((χ g : k) - 1) • u) {w : W}
    (hw : w ∈ σ.charEigenspace χ) : f w = 0 := by
  have h := congr($hf w)
  rw [LinearMap.comp_apply, (σ.mem_charEigenspace_iff χ).1 hw g, map_smul] at h
  refine hinj ?_
  simp only [sub_smul, one_smul, h, sub_self, smul_zero]

/-- **Eigensubmodules along `ι` are stable under the elements commuting with `Δ`.** If `g`
commutes with every `ι d`, then `ρ g` carries the `ω`-eigensubmodule of the restriction `ρ.comp ι`
into itself; for commutative `G` this is every `g`. -/
theorem apply_mem_charEigenspace_of_forall_commute {Δ : Type*} [Monoid Δ] {ι : Δ →* G}
    {ω : Δ →* kˣ} {g : G} (hg : ∀ d, Commute g (ι d)) {v : V}
    (hv : v ∈ charEigenspace (ρ.comp ι) ω) : ρ g v ∈ charEigenspace (ρ.comp ι) ω := by
  simp only [mem_charEigenspace_iff, MonoidHom.comp_apply] at hv ⊢
  intro d
  have hc : ρ (ι d) (ρ g v) = ρ g (ρ (ι d) v) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← (hg d).eq, map_mul, mul_apply_eq_comp]
  rw [hc, hv d, map_smul]

/-- **The monoid algebra acts on `V^χ` through `χ`.** An element `x = ∑_g x_g [g]` of the monoid
algebra, with coefficients in any commutative semiring `R` over which `V` is a module compatibly
with `k`, acts on a vector `v` of `V^χ` by the scalar `χ(x) = ∑_g x_g χ(g)`. -/
theorem lift_apply_of_mem_charEigenspace {R : Type*} [CommSemiring R] [Algebra R k] [Module R V]
    [IsScalarTower R k V] {v : V} (hv : v ∈ ρ.charEigenspace χ) (x : MonoidAlgebra R G) :
    MonoidAlgebra.lift R (Module.End k V) G ρ x v =
      MonoidAlgebra.lift R k G ((Units.coeHom k).comp χ) x • v := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_smul]
  | single g r => simp [(ρ.mem_charEigenspace_iff χ).1 hv g, smul_assoc]

namespace IntertwiningMap

variable {ρ}

/-- **Intertwining maps preserve eigensubmodules**: an intertwining map `f : ρ → σ` carries
`V^χ` into `W^χ`. -/
theorem apply_mem_charEigenspace (f : IntertwiningMap ρ σ) {v : V}
    (hv : v ∈ ρ.charEigenspace χ) : f v ∈ σ.charEigenspace χ := by
  rw [mem_charEigenspace_iff] at hv ⊢
  intro g
  rw [← f.isIntertwining, hv, map_smul]

/-- The restriction `V^χ → W^χ` of an intertwining map `f : ρ → σ`. -/
def charEigenspaceMap (f : IntertwiningMap ρ σ) :
    ρ.charEigenspace χ →ₗ[k] σ.charEigenspace χ :=
  f.toLinearMap.restrict fun _ => f.apply_mem_charEigenspace χ

/-- The restriction of `f` to `V^χ` acts as `f`. -/
@[simp]
theorem coe_charEigenspaceMap_apply (f : IntertwiningMap ρ σ) (v : ρ.charEigenspace χ) :
    (f.charEigenspaceMap χ v : W) = f v :=
  (rfl)

/-- The identity restricts to the identity of `V^χ`. -/
@[simp]
theorem charEigenspaceMap_id : (IntertwiningMap.id ρ).charEigenspaceMap χ = LinearMap.id :=
  (rfl)

/-- Restriction to `χ`-eigensubmodules is compatible with composition. -/
theorem charEigenspaceMap_comp (f : IntertwiningMap σ τ) (f' : IntertwiningMap ρ σ) :
    (f.comp f').charEigenspaceMap χ = f.charEigenspaceMap χ ∘ₗ f'.charEigenspaceMap χ :=
  (rfl)

/-- Taking `χ`-eigensubmodules preserves injectivity. -/
theorem charEigenspaceMap_injective {f : IntertwiningMap ρ σ} (hf : Function.Injective f) :
    Function.Injective (f.charEigenspaceMap χ) := fun _ _ h =>
  Subtype.ext <| hf <| congrArg Subtype.val h

/-- The restriction of an intertwining map is surjective exactly when the image of the
source eigensubmodule equals the target eigensubmodule. -/
theorem charEigenspaceMap_surjective_iff (f : IntertwiningMap ρ σ) :
    Function.Surjective (f.charEigenspaceMap χ) ↔
      (ρ.charEigenspace χ).map f.toLinearMap = σ.charEigenspace χ := by
  rw [charEigenspaceMap, LinearMap.surjective_restrict_iff]

/-- **Injective intertwining maps reflect eigenvectors**: if `f : ρ → σ` is injective, then `f v`
lies in `W^χ` exactly when `v` lies in `V^χ`. -/
theorem apply_mem_charEigenspace_iff {f : IntertwiningMap ρ σ} (hf : Function.Injective f)
    {v : V} : f v ∈ σ.charEigenspace χ ↔ v ∈ ρ.charEigenspace χ := by
  refine ⟨fun h => ?_, f.apply_mem_charEigenspace χ⟩
  rw [mem_charEigenspace_iff] at h ⊢
  exact fun g => hf (by rw [f.isIntertwining, h, map_smul])

/-- **Exact eigenclass lifting.** Let `f : ρ → σ` be an injective intertwining map and `g : W → U`
a function whose zero fiber is the range of `f`. Then every `χ`-eigenvector `w` of `σ` with
`g w = 0` is the image of a unique `χ`-eigenvector of `ρ`.

No hypothesis on `G` or `k` is needed, and `g` need not intertwine anything: the preimage exists by
exactness and is unique by injectivity, and it is an eigenvector because `f` reflects eigenvectors
(`Representation.IntertwiningMap.apply_mem_charEigenspace_iff`). -/
theorem existsUnique_mem_charEigenspace_apply_eq {U : Type*} [Zero U] {f : IntertwiningMap ρ σ}
    (hf : Function.Injective f) {g : W → U} (h : Function.Exact f g) {w : W}
    (hw : w ∈ σ.charEigenspace χ) (hgw : g w = 0) :
    ∃! v, v ∈ ρ.charEigenspace χ ∧ f v = w := by
  obtain ⟨v, rfl⟩ := (h w).1 hgw
  exact ⟨v, ⟨(apply_mem_charEigenspace_iff χ hf).1 hw, rfl⟩, fun v' hv' => hf hv'.2⟩

/-- **An exact sequence with an element of nontrivial character acting trivially on the cokernel
identifies the eigensubmodules.** Let `f : ρ → σ` be an injective intertwining map and `g : W → U`
a linear map with `range f = ker g`. If some `s ∈ G` satisfies `g ∘ σ(s) = g` and
multiplication by `χ(s) - 1` is injective on `U`, for instance because `χ(s) - 1` is a unit of `k`,
then `f` restricts to a bijection `V^χ → W^χ`: `g` kills `W^χ`
(`Representation.apply_eq_zero_of_mem_charEigenspace`), so every eigenvector of `σ` lifts
(`Representation.IntertwiningMap.existsUnique_mem_charEigenspace_apply_eq`).

No finiteness of `G` and no invertibility of `#G` are needed, in contrast to
`Representation.IntertwiningMap.exact_charEigenspaceMap`. -/
theorem charEigenspaceMap_bijective {f : IntertwiningMap ρ σ}
    (hf : Function.Injective f) {g : W →ₗ[k] U} (h : Function.Exact f g) {s : G}
    (hg : g ∘ₗ σ s = g) (hinj : Function.Injective fun u : U => ((χ s : k) - 1) • u) :
    Function.Bijective (f.charEigenspaceMap χ) := by
  refine ⟨charEigenspaceMap_injective χ hf, fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨v, ⟨hv, hfv⟩, -⟩ := existsUnique_mem_charEigenspace_apply_eq χ hf h hw
    (apply_eq_zero_of_mem_charEigenspace χ hg hinj hw)
  exact ⟨⟨v, hv⟩, Subtype.ext hfv⟩

end IntertwiningMap

variable {ρ}

/-- **Equivalent representations have equivalent eigensubmodules**: an equivalence `e : ρ ≃ σ`
restricts to a linear equivalence `V^χ ≃ W^χ`. -/
def Equiv.charEigenspaceEquiv (e : ρ.Equiv σ) : ρ.charEigenspace χ ≃ₗ[k] σ.charEigenspace χ where
  __ := e.toIntertwiningMap.charEigenspaceMap χ
  invFun := e.symm.toIntertwiningMap.charEigenspaceMap χ
  left_inv v := Subtype.ext (e.symm_apply_apply v)
  right_inv w := Subtype.ext (e.apply_symm_apply w)

/-- The restriction of an equivalence to `V^χ` acts as the equivalence. -/
@[simp]
theorem Equiv.coe_charEigenspaceEquiv_apply (e : ρ.Equiv σ) (v : ρ.charEigenspace χ) :
    (e.charEigenspaceEquiv χ v : W) = e v :=
  (rfl)

/-- The inverse of the restriction of an equivalence acts as the inverse equivalence. -/
@[simp]
theorem Equiv.coe_charEigenspaceEquiv_symm_apply (e : ρ.Equiv σ) (w : σ.charEigenspace χ) :
    ((e.charEigenspaceEquiv χ).symm w : V) = e.symm w :=
  (rfl)

end Monoid

section Group

variable [Group G] (ρ : Representation k G V) (χ : G →* kˣ)

/-- **The `χ`-eigensubmodule is the invariants of the twist by `χ⁻¹`.** -/
theorem charEigenspace_eq_invariants_charTwist :
    ρ.charEigenspace χ = (charTwist χ⁻¹ ρ).invariants := by
  ext v
  simp only [mem_charEigenspace_iff_inv_smul, mem_invariants, charTwist_apply_apply,
    inv_apply]

/-- The eigensubmodule of the trivial character is the space of invariants. -/
@[simp]
theorem charEigenspace_one : ρ.charEigenspace 1 = ρ.invariants := by
  ext v
  simp [mem_invariants]

variable {ρ χ} in
/-- **An operator inverting the action inverts the characters.** If `w` satisfies
`w * ρ g = ρ g⁻¹ * w` for every `g`, it maps `V^χ` into `V^{χ⁻¹}`. For an involution `w`, this
says that `w` conjugates `ρ g` to `ρ g⁻¹`. -/
theorem apply_mem_charEigenspace_inv {w : Module.End k V} (hw : ∀ g, w * ρ g = ρ g⁻¹ * w) {v : V}
    (hv : v ∈ ρ.charEigenspace χ) : w v ∈ ρ.charEigenspace χ⁻¹ := by
  rw [mem_charEigenspace_iff] at hv ⊢
  intro g
  have h := congr($(hw g⁻¹) v)
  simp only [mul_apply_eq_comp, inv_inv, hv, map_smul] at h
  rw [← h, inv_apply, map_inv]

/-- **An involution inverting the action identifies `V^χ` with `V^{χ⁻¹}`.** If `w * w = 1` and
`w * ρ g = ρ g⁻¹ * w` for every `g`, then `w` restricts to a linear equivalence
`V^χ ≃ V^{χ⁻¹}`, whose inverse is again the restriction of `w`. -/
def charEigenspaceEquivInv {w : Module.End k V} (hw : w * w = 1)
    (hwρ : ∀ g, w * ρ g = ρ g⁻¹ * w) : ρ.charEigenspace χ ≃ₗ[k] ρ.charEigenspace χ⁻¹ where
  __ := w.restrict fun _ ↦ apply_mem_charEigenspace_inv hwρ
  invFun v := ⟨w v, by simpa using apply_mem_charEigenspace_inv hwρ v.property⟩
  left_inv v := Subtype.ext <| by simpa using congr($hw v)
  right_inv v := Subtype.ext <| by simpa using congr($hw v)

/-- The equivalence `V^χ ≃ V^{χ⁻¹}` given by an involution `w` acts as `w`. -/
@[simp]
theorem coe_charEigenspaceEquivInv_apply {w : Module.End k V} (hw : w * w = 1)
    (hwρ : ∀ g, w * ρ g = ρ g⁻¹ * w) (v : ρ.charEigenspace χ) :
    (ρ.charEigenspaceEquivInv χ hw hwρ v : V) = w v :=
  (rfl)

/-- The inverse of the equivalence `V^χ ≃ V^{χ⁻¹}` given by an involution `w` acts as `w`. -/
@[simp]
theorem coe_charEigenspaceEquivInv_symm_apply {w : Module.End k V} (hw : w * w = 1)
    (hwρ : ∀ g, w * ρ g = ρ g⁻¹ * w) (v : ρ.charEigenspace χ⁻¹) :
    ((ρ.charEigenspaceEquivInv χ hw hwρ).symm v : V) = w v :=
  (rfl)

/-- **An element normalizing a subgroup permutes its eigensubmodules.** Let `g ∈ G` act on the
subgroup `H` by the automorphism `α`, that is, `α h = g h g⁻¹`. Then `ρ g v` is an eigenvector of
`H` for `χ` exactly when `v` is one for `χ ∘ α`. -/
theorem apply_mem_charEigenspace_comp_subtype_iff {H : Subgroup G} {g : G} {α : H ≃* H}
    (hα : ∀ h, (α h : G) = g * h * g⁻¹) {χ : H →* kˣ} {v : V} :
    ρ g v ∈ charEigenspace (ρ.comp H.subtype) χ ↔
      v ∈ charEigenspace (ρ.comp H.subtype) (χ.comp (α : H →* H)) := by
  simp only [mem_charEigenspace_iff]
  refine α.surjective.forall.trans (forall_congr' fun h ↦ ?_)
  have key : ρ (α h) (ρ g v) = ρ g (ρ h v) := by
    simp only [← mul_apply_eq_comp, ← map_mul, hα, inv_mul_cancel_right]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_ofClass, key,
    ← map_smul, (ρ.apply_bijective g).injective.eq_iff]

/-- If `g ∈ G` acts on the subgroup `H` by the automorphism `α h = g h g⁻¹`, then `ρ g` is an
isomorphism from the eigensubmodule of `H` for `χ ∘ α` onto the eigensubmodule for `χ`. -/
def charEigenspaceConjEquiv {H : Subgroup G} {g : G} {α : H ≃* H}
    (hα : ∀ h, (α h : G) = g * h * g⁻¹) (χ : H →* kˣ) :
    charEigenspace (ρ.comp H.subtype) (χ.comp (α : H →* H)) ≃ₗ[k]
      charEigenspace (ρ.comp H.subtype) χ where
  __ := (ρ g).restrict fun _ ↦ (ρ.apply_mem_charEigenspace_comp_subtype_iff hα).2
  invFun v := ⟨ρ g⁻¹ v, (ρ.apply_mem_charEigenspace_comp_subtype_iff hα).1 <| by simp⟩
  left_inv v := Subtype.ext (ρ.inv_self_apply g v)
  right_inv v := Subtype.ext (ρ.self_inv_apply g v)

/-- The isomorphism of eigensubmodules given by an element `g` normalizing `H` acts as `ρ g`. -/
@[simp]
theorem coe_charEigenspaceConjEquiv_apply {H : Subgroup G} {g : G} {α : H ≃* H}
    (hα : ∀ h, (α h : G) = g * h * g⁻¹) (χ : H →* kˣ)
    (v : charEigenspace (ρ.comp H.subtype) (χ.comp (α : H →* H))) :
    (ρ.charEigenspaceConjEquiv hα χ v : V) = ρ g v :=
  (rfl)

/-- The inverse of the isomorphism given by an element `g` normalizing `H` acts as `ρ g⁻¹`. -/
@[simp]
theorem coe_charEigenspaceConjEquiv_symm_apply {H : Subgroup G} {g : G} {α : H ≃* H}
    (hα : ∀ h, (α h : G) = g * h * g⁻¹) (χ : H →* kˣ)
    (v : charEigenspace (ρ.comp H.subtype) χ) :
    ((ρ.charEigenspaceConjEquiv hα χ).symm v : V) = ρ g⁻¹ v :=
  (rfl)

/-- **Eigenvectors of the contragredient.** A linear form `ψ` lies in the `χ`-eigensubmodule of
the dual representation exactly when `ψ(ρ(g) v) = χ(g)⁻¹ ψ(v)` for every `g` and `v`. -/
theorem mem_charEigenspace_dual_iff {ψ : Dual k V} :
    ψ ∈ ρ.dual.charEigenspace χ ↔ ∀ g v, ψ (ρ g v) = (((χ g)⁻¹ : kˣ) : k) * ψ v := by
  rw [mem_charEigenspace_iff]
  refine ⟨fun h g v => ?_, fun h g => LinearMap.ext fun v => ?_⟩
  · have := LinearMap.congr_fun (h g⁻¹) v
    simpa [dual_apply, Dual.transpose_apply] using this
  · simp [dual_apply, Dual.transpose_apply, h]

end Group

section Finite

variable [Group G] [Fintype G] (ρ : Representation k G V) {σ : Representation k G W}
  {τ : Representation k G U} (χ : G →* kˣ)

/-- **The character sum** `S_χ(v) = ∑ g, χ(g)⁻¹ ρ(g) v` of a linear character `χ` of a finite
group. It is unnormalised: no invertibility of `#G` is needed. It is defined as the group sum
`Representation.norm` of the twist `Representation.charTwist χ⁻¹ ρ`;
`Representation.charSum_apply` expands it. -/
noncomputable def charSum : Module.End k V :=
  (charTwist χ⁻¹ ρ).norm

/-- The character sum is the `χ⁻¹`-weighted sum of the operators `ρ g`. -/
theorem charSum_eq_sum : ρ.charSum χ = ∑ g, (((χ g)⁻¹ : kˣ) : k) • ρ g := by
  simp [charSum, Representation.norm]

/-- The character sum of `v` is the `χ⁻¹`-weighted sum of the vectors `ρ g v`. -/
theorem charSum_apply (v : V) : ρ.charSum χ v = ∑ g, (((χ g)⁻¹ : kˣ) : k) • ρ g v := by
  simp [charSum_eq_sum]

/-- The character sum of the trivial character is the group sum `Representation.norm`. -/
@[simp]
theorem charSum_one : ρ.charSum 1 = ρ.norm := by
  simp [charSum_eq_sum, Representation.norm]

/-- For the trivial group the character sum is the identity. -/
theorem charSum_of_subsingleton [Subsingleton G] : ρ.charSum χ = 1 := by
  rw [charSum_eq_sum, Fintype.sum_subsingleton _ 1]
  simp

/-- **The character sum lands in the eigensubmodule**: `S_χ(v) ∈ V^χ`. -/
theorem charSum_apply_mem (v : V) : ρ.charSum χ v ∈ ρ.charEigenspace χ := by
  rw [charEigenspace_eq_invariants_charTwist, mem_invariants, charSum]
  exact fun g => self_norm_apply _ g v

/-- On the eigensubmodule the character sum is multiplication by the order of the group. -/
theorem charSum_apply_of_mem {v : V} (hv : v ∈ ρ.charEigenspace χ) :
    ρ.charSum χ v = Nat.card G • v := by
  rw [mem_charEigenspace_iff_inv_smul] at hv
  simp [charSum_apply, hv, Nat.card_eq_fintype_card]

/-- On invariant vectors the character sum is multiplication by `∑ g, χ(g)⁻¹`. -/
theorem charSum_apply_of_mem_invariants {v : V} (hv : v ∈ ρ.invariants) :
    ρ.charSum χ v = (∑ g, (((χ g)⁻¹ : kˣ) : k)) • v := by
  rw [mem_invariants] at hv
  simp [charSum_apply, hv, Finset.sum_smul]

/-- **A nontrivial character sum lands in any submodule containing the differences
`ρ(g) v - v`** when the coefficients form a domain: since `∑ g, χ(g)⁻¹ = 0`, the character sum is
`S_χ(v) = ∑ g, χ(g)⁻¹ (ρ(g) v - v)`. For `W = ⊥` this is
`Representation.charSum_apply_eq_zero_of_mem_invariants`. -/
theorem charSum_apply_mem_of_forall_sub_mem [IsDomain k] (hχ : χ ≠ 1) {W : Submodule k V}
    {v : V} (hv : ∀ g, ρ g v - v ∈ W) : ρ.charSum χ v ∈ W := by
  have hχ' : (Units.coeHom k).comp χ⁻¹ ≠ 1 := fun h ↦ hχ <| MonoidHom.ext fun g ↦ by
    simpa using DFunLike.congr_fun h g
  have hsum := sum_hom_units_eq_zero _ hχ'
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    inv_apply] at hsum
  have h : ρ.charSum χ v = ∑ g, (((χ g)⁻¹ : kˣ) : k) • (ρ g v - v) := by
    simp only [charSum_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum,
      zero_smul, sub_zero]
  rw [h]
  exact W.sum_mem fun g _ ↦ W.smul_mem _ (hv g)

/-- **A nontrivial character sum kills invariant vectors** when the coefficients form a domain,
since then `∑ g, χ(g)⁻¹ = 0`. Over a ring with zero divisors this fails: for the group of order two
acting trivially on `ZMod 8` and the character with value `3`, `S_χ(1) = 1 + 3 = 4`. -/
theorem charSum_apply_eq_zero_of_mem_invariants [IsDomain k] (hχ : χ ≠ 1) {v : V}
    (hv : v ∈ ρ.invariants) : ρ.charSum χ v = 0 := by
  rw [mem_invariants] at hv
  simpa using ρ.charSum_apply_mem_of_forall_sub_mem χ hχ (W := ⊥) fun g ↦ by simp [hv g]

/-- **The character sum squares to the group order times itself**: `S_χ ∘ S_χ = #G • S_χ`. -/
theorem charSum_comp_charSum : ρ.charSum χ ∘ₗ ρ.charSum χ = Nat.card G • ρ.charSum χ :=
  LinearMap.ext fun v => ρ.charSum_apply_of_mem χ (ρ.charSum_apply_mem χ v)

/-- **The translation law**: `S_χ(ρ(g) v) = χ(g) S_χ(v)`. -/
@[simp]
theorem charSum_self_apply (g : G) (v : V) :
    ρ.charSum χ (ρ g v) = (χ g : k) • ρ.charSum χ v := by
  have h := norm_self_apply (charTwist χ⁻¹ ρ) g v
  rw [charTwist_apply_apply, map_smul, inv_apply] at h
  rw [charSum, ← h, ← Units.smul_def, ← Units.smul_def, smul_inv_smul]

/-- The translation law as an identity of operators: `S_χ ∘ ρ(g) = χ(g) S_χ`. -/
@[simp]
theorem charSum_comp_self (g : G) : ρ.charSum χ ∘ₗ ρ g = (χ g : k) • ρ.charSum χ :=
  LinearMap.ext fun v => ρ.charSum_self_apply χ g v

/-- **The Euler-factor identity**: `S_χ(u - ρ(φ⁻¹) u) = (1 - χ(φ)⁻¹) S_χ(u)`. For `φ` a Frobenius,
this turns the Euler factor `1 - Fr⁻¹` into the scalar `1 - χ(Fr)⁻¹`. -/
theorem charSum_sub_self_inv_apply (φ : G) (u : V) :
    ρ.charSum χ (u - ρ φ⁻¹ u) = (1 - (((χ φ)⁻¹ : kˣ) : k)) • ρ.charSum χ u := by
  rw [map_sub, charSum_self_apply, map_inv, sub_smul, one_smul]

/-- **Intertwining maps commute with character sums**: `f(S_χ v) = S_χ(f v)`. -/
theorem IntertwiningMap.map_charSum (f : IntertwiningMap ρ σ) (v : V) :
    f (ρ.charSum χ v) = σ.charSum χ (f v) := by
  simp only [charSum_apply, map_sum, map_smul, f.isIntertwining]

/-- **The character sum maps onto the eigensubmodule** when the order of the group is a unit: this
is `Representation.range_norm_eq_invariants` for the twist of `ρ` by `χ⁻¹`. -/
theorem range_charSum (hG : IsUnit (Nat.card G : k)) :
    LinearMap.range (ρ.charSum χ) = ρ.charEigenspace χ := by
  rw [Nat.card_eq_fintype_card] at hG
  let := hG.invertible
  rw [charSum, range_norm_eq_invariants, charEigenspace_eq_invariants_charTwist]

end Finite

section Exact

variable [Group G] [Finite G] {ρ : Representation k G V} {σ : Representation k G W}
  {τ : Representation k G U} (χ : G →* kˣ)

namespace IntertwiningMap

/-- A preimage under `f` of a vector of `W^χ` can be chosen in `V^χ`, when `#G` is a unit. -/
private theorem exists_mem_charEigenspace_apply_eq (hG : IsUnit (Nat.card G : k))
    (f : IntertwiningMap ρ σ) {v : V} (hv : f v ∈ σ.charEigenspace χ) :
    ∃ v' ∈ ρ.charEigenspace χ, f v' = f v := by
  have : Fintype G := Fintype.ofFinite G
  refine ⟨((hG.unit⁻¹ : kˣ) : k) • ρ.charSum χ v,
    Submodule.smul_mem _ _ (ρ.charSum_apply_mem χ v), ?_⟩
  rw [map_smul, map_charSum, charSum_apply_of_mem _ _ hv, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    IsUnit.val_inv_mul, one_smul]

/-- **Taking eigensubmodules preserves surjections** when the order of the group is a unit. -/
theorem charEigenspaceMap_surjective (hG : IsUnit (Nat.card G : k))
    {f : IntertwiningMap ρ σ} (hf : Function.Surjective f) :
    Function.Surjective (f.charEigenspaceMap χ) := by
  rintro ⟨w, hw⟩
  obtain ⟨v, rfl⟩ := hf w
  obtain ⟨v', hv', hfv'⟩ := exists_mem_charEigenspace_apply_eq χ hG f hw
  exact ⟨⟨v', hv'⟩, Subtype.ext hfv'⟩

/-- **Taking eigensubmodules is exact** when the order of the group is a unit: an exact sequence
`V → W → U` of representations gives an exact sequence `V^χ → W^χ → U^χ`. -/
theorem exact_charEigenspaceMap (hG : IsUnit (Nat.card G : k)) {f : IntertwiningMap ρ σ}
    {f' : IntertwiningMap σ τ} (h : Function.Exact f f') :
    Function.Exact (f.charEigenspaceMap χ) (f'.charEigenspaceMap χ) := by
  rintro ⟨w, hw⟩
  constructor
  · intro hw0
    obtain ⟨v, rfl⟩ := (h w).1 (congrArg Subtype.val hw0)
    obtain ⟨v', hv', hfv'⟩ := exists_mem_charEigenspace_apply_eq χ hG f hw
    exact ⟨⟨v', hv'⟩, Subtype.ext hfv'⟩
  · rintro ⟨v, hv⟩
    rw [← hv]
    exact Subtype.ext <| (h _).2 ⟨v, rfl⟩

/-- **Multiplicities are additive in short exact sequences.** Over a field in which `#G` is
invertible, the dimensions of the `χ`-eigenspaces in a short exact sequence `0 → V → W → U → 0`
with `W` finite-dimensional satisfy `dim W^χ = dim V^χ + dim U^χ`. -/
theorem finrank_charEigenspace_eq_add {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [AddCommGroup U] [Module K U]
    {ρ : Representation K G V} {σ : Representation K G W} {τ : Representation K G U}
    (χ : G →* Kˣ) (hG : IsUnit (Nat.card G : K)) {f : IntertwiningMap ρ σ}
    {f' : IntertwiningMap σ τ} (hf : Function.Injective f) (hf' : Function.Surjective f')
    (h : Function.Exact f f') :
    finrank K (σ.charEigenspace χ) =
      finrank K (ρ.charEigenspace χ) + finrank K (τ.charEigenspace χ) :=
  (exact_charEigenspaceMap χ hG h).finrank_eq_add (charEigenspaceMap_injective χ hf)
    (charEigenspaceMap_surjective χ hG hf')

end IntertwiningMap

end Exact

section StableLine

variable {K : Type*} [Field K] [Module K V] [Group G] (ρ : Representation K G V)

/-- **The character of a stable line.** Over a field, a nonzero vector `v` spanning a line stable
under every `ρ g` lies in the `χ`-eigensubmodule of some linear character `χ`: the group acts on
the line `K v` through `χ`. -/
theorem exists_mem_charEigenspace_of_apply_mem_span {v : V} (hv : v ≠ 0)
    (h : ∀ g, ρ g v ∈ Submodule.span K {v}) : ∃ χ : G →* Kˣ, v ∈ ρ.charEigenspace χ := by
  let f : G →* ρ.eigenSubgroup v := (MonoidHom.id G).codRestrict (ρ.eigenSubgroup v) fun g ↦
    ρ.mem_eigenSubgroup_iff_exists_smul.mpr <|
      (Submodule.mem_span_singleton.mp (h g)).imp fun _ hc ↦ hc.symm
  refine ⟨(ρ.eigenCharacter (smul_left_injective K hv)).comp f, (mem_charEigenspace_iff _ _).mpr ?_⟩
  intro g
  simpa [f] using (ρ.eigenCharacter_apply_smul (smul_left_injective K hv) (f g)).symm

/-- **The multiplicity of a character in a line.** If a representation over a field is spanned by a
nonzero vector `v` on which the group acts through the character `ψ`, then its `χ`-eigenspace is a
line for `χ = ψ` and zero for `χ ≠ ψ`. -/
theorem finrank_charEigenspace_of_span_singleton_eq_top {v : V} (hv : v ≠ 0)
    (hspan : Submodule.span K {v} = ⊤) {ψ : G →* Kˣ} (hψ : v ∈ ρ.charEigenspace ψ)
    (χ : G →* Kˣ) [Decidable (χ = ψ)] :
    finrank K (ρ.charEigenspace χ) = if χ = ψ then 1 else 0 := by
  split_ifs with h
  · have htop : ρ.charEigenspace χ = ⊤ := by
      rwa [eq_top_iff, ← hspan, Submodule.span_singleton_le_iff_mem, h]
    rw [htop, ← hspan, finrank_span_singleton hv]
  · have hbot : ρ.charEigenspace χ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top (x := w))
      by_contra hcv
      refine h (MonoidHom.ext fun g ↦ Units.ext (smul_left_injective K hcv ?_))
      have h1 := (mem_charEigenspace_iff ρ χ).1 hw g
      rw [map_smul, (mem_charEigenspace_iff ρ ψ).1 hψ g, smul_comm] at h1
      exact h1.symm
    rw [hbot, finrank_bot]

end StableLine

end Representation
