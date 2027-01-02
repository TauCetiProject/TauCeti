/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Support
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.RingTheory.CohenMacaulay.Catenary
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Regular.Tor

/-!
# The codimension formula in Cohen–Macaulay rings

For an ideal `I` of a ring `R` and a prime `p ⊇ I`, the closed subset `V(I)` of `Spec R` has local
codimension `ht p - ht (p / I)` at `p`: the height of `p` in `Spec R` minus its height in
`Spec (R ⧸ I)`. In every ring this is at least the height of `I`
(`Ideal.height_add_height_map_quotientMk_le`), with equality at the minimal primes of `I` of least
height. In a Cohen–Macaulay ring equality also holds at some maximal ideal, so the infimum of the
local codimensions of `V(I)` over its closed points is the height of `I`. This is what computes
codimensions on a formal spectrum `Spf A`, whose points are the open primes of `A`: they include
all maximal ideals, but in general no minimal prime of `I`. Indeed, a prime `q ⊇ I` of height
`ht I` lies in a maximal ideal `m`, and in the Cohen–Macaulay local ring `R_m` heights add:
`ht q + ht (m / q) = ht m` (`Module.IsCohenMacaulay.height_add_height_map_quotientMk`). Since
`ht (m / q) ≤ ht (m / I)`, the local codimension of `V(I)` at `m` is at most `ht I`.

If moreover every maximal ideal of `R` has the same height `d`, then
`ht I + dim (R ⧸ I) = d` for every proper ideal `I`: the codimension of `V(I)` is `d - dim V(I)`.
For a Noetherian local ring that is Cohen–Macaulay over itself this says that
`ht I + dim (R ⧸ I) = dim R`, extending the dimension formula for primes
(`Module.IsCohenMacaulay.height_add_ringKrullDim_quotient`, Stacks, Lemma 10.103.10 (0AAF)) to all
proper ideals. These are the algebraic forms of the codimension formula for closed formal
subschemes of Cohen–Macaulay formal schemes, whose local rings are computed by localizations of the
coordinate rings of their affine charts.

The Cohen–Macaulay hypothesis is needed. In the local ring at the origin of the union of a plane and
a line meeting it transversally, `k[x, y, z]_{(x, y, z)} ⧸ (x z, y z)`, the ideal `(x, y)` of the
line is a minimal prime, of height `0`, while the line has dimension `1` and the ring has
dimension `2`.

The expected codimension also controls `Tor`. Let `B` be a Cohen–Macaulay quotient of `R`, and let
`V(r₁, …, rₘ) ∩ Spec B = V(K) ∪ V(K')`, where `r₁, …, rₘ` is a regular sequence in `R` and `V(K)`
has the expected codimension `m` in `Spec B`. Away from `V(K')` the sequence generates `K` in `B`,
so it is regular there, and the modules `Tor_n^R(R ⧸ (r₁, …, rₘ), B)` with `n > 0` are supported on
`V(K')` (`TauCeti.Ring.IsCohenMacaulay.le_of_mem_support_Tor_succ`).

## Main results

* `Ideal.height_comap_sub_height_le_of_surjective`: the height difference decreases weakly along
  inclusions of primes when the source is Cohen–Macaulay at the larger prime's preimage.
* `Ideal.exists_isMaximal_height_add_height_map_quotientMk_eq`: in a Cohen–Macaulay ring, a proper
  ideal `I` lies in a maximal ideal `m` with `ht I + ht (m / I) = ht m`.
* `Ideal.iInf_isMaximal_height_sub_height_map_quotientMk`: in a Cohen–Macaulay ring, the infimum
  over the maximal ideals `m ⊇ I` of `ht m - ht (m / I)` is `ht I`.
* `Ideal.height_add_ringKrullDim_quotient_eq_of_forall_isMaximal`: in a Cohen–Macaulay ring whose
  maximal ideals all have height `d`, `ht I + dim (R ⧸ I) = d` for every proper ideal `I`.
* `Module.IsCohenMacaulay.height_add_ringKrullDim_quotient_of_ne_top`: in a Noetherian local ring
  that is Cohen–Macaulay over itself, `ht I + dim (R ⧸ I) = dim R` for every proper ideal `I`.
* `TauCeti.Ring.IsCohenMacaulay.le_of_mem_support_Tor_succ`: if one component has the expected
  codimension, the higher `Tor` modules are supported on the other component.

## References

* [Stacks Project, Lemma 10.103.10](https://stacks.math.columbia.edu/tag/0AAF)
* H. Matsumura, *Commutative Ring Theory*, Theorem 17.4 (i).
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  Appendix B.1.
-/

public section

universe u

namespace Ideal

open TauCeti

variable {R : Type u} [CommRing R]

/-- For a surjection from a noetherian ring, the height difference between a prime's
preimage and the prime itself cannot increase under specialization if the source is
Cohen–Macaulay at the preimage of the specialization. -/
theorem height_comap_sub_height_le_of_surjective [IsNoetherianRing R]
    {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Surjective f)
    {p q : Ideal S} [p.IsPrime] [q.IsPrime] (hpq : p ≤ q)
    (hcm : Module.IsCohenMacaulay (Localization.AtPrime (q.comap f))
      (Localization.AtPrime (q.comap f))) :
    (q.comap f).height - q.height ≤ (p.comap f).height - p.height := by
  -- Heights add upstairs, whereas downstairs concatenation gives an inequality.
  have h := hcm.height_add_height_map_quotientMk (comap_mono (f := f) hpq)
  rw [height_comap_map_quotientMk_of_surjective hf] at h
  exact (tsub_le_tsub h.ge (height_add_height_map_quotientMk_le hpq)).trans
    add_tsub_add_le_tsub_right

/-- **The codimension of `V(I)` is attained at a closed point.** In a Cohen–Macaulay ring, a proper
ideal `I` lies in a maximal ideal `m` at which `ht I + ht (m / I) = ht m`, where `m / I` is the
image of `m` in `R ⧸ I`: the local codimension `ht m - ht (m / I)` of `V(I)` at `m` is `ht I`. -/
theorem exists_isMaximal_height_add_height_map_quotientMk_eq [Ring.IsCohenMacaulay R] {I : Ideal R}
    (hI : I ≠ ⊤) :
    ∃ m : Ideal R, m.IsMaximal ∧ I ≤ m ∧ I.height + (m.map (Quotient.mk I)).height = m.height := by
  -- A prime `q ⊇ I` of height `ht I`, and a maximal ideal `m ⊇ q`.
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (height_ne_top hI)
  obtain ⟨q, hq, hIq, hqn⟩ := exists_isPrime_height_eq hn.symm
  obtain ⟨m, hm, hqm⟩ := exists_le_maximal q hq.ne_top
  refine ⟨m, hm, hIq.trans hqm, (height_add_height_map_quotientMk_le (hIq.trans hqm)).antisymm ?_⟩
  calc m.height = q.height + (m.map (Quotient.mk q)).height :=
        ((Ring.IsCohenMacaulay.isCohenMacaulay_localization m).height_add_height_map_quotientMk
          hqm).symm
    _ ≤ I.height + (m.map (Quotient.mk I)).height := by
        rw [hqn, ← hn]
        gcongr
        exact height_map_quotientMk_le_height_map_quotientMk hIq hqm

/-- **The codimension of `V(I)` in a Cohen–Macaulay ring is computed at closed points.** The
infimum over the maximal ideals `m ⊇ I` of the local codimension `ht m - ht (m / I)` of `V(I)` at
`m` is `ht I`, where `m / I` is the image of `m` in `R ⧸ I`. Both sides are `⊤` when `I = ⊤`. -/
theorem iInf_isMaximal_height_sub_height_map_quotientMk [Ring.IsCohenMacaulay R] (I : Ideal R) :
    ⨅ (m : Ideal R) (_ : m.IsMaximal) (_ : I ≤ m), (m.height - (m.map (Quotient.mk I)).height) =
      I.height := by
  rcases eq_or_ne I ⊤ with rfl | hI
  · simp only [height_top, iInf_eq_top]
    exact fun m hm hle ↦ absurd (top_le_iff.mp hle) hm.ne_top
  -- The local codimensions are finite differences, since primes of `R ⧸ I` have finite height.
  have hfin (m : Ideal R) [m.IsPrime] (hIm : I ≤ m) : (m.map (Quotient.mk I)).height ≠ ⊤ :=
    have := isPrime_map_quotientMk_of_isPrime hIm
    height_ne_top_of_isPrime
  refine le_antisymm ?_ (le_iInf₂ fun m _ ↦ le_iInf fun hIm ↦
    ENat.le_sub_of_add_le_right (hfin m hIm) (height_add_height_map_quotientMk_le hIm))
  obtain ⟨m, hm, hIm, h⟩ := exists_isMaximal_height_add_height_map_quotientMk_eq hI
  refine (iInf₂_le m hm).trans ((iInf_le _ hIm).trans_eq ?_)
  rw [← h, (ENat.addLECancellable_of_ne_top (hfin m hIm)).add_tsub_cancel_right]

/-- **The codimension formula in an equidimensional Cohen–Macaulay ring.** If `R` is a
Cohen–Macaulay ring all of whose maximal ideals have height `d`, then `ht I + dim (R ⧸ I) = d` for
every proper ideal `I`: the codimension of `V(I)` in `Spec R` is `d - dim V(I)`. -/
theorem height_add_ringKrullDim_quotient_eq_of_forall_isMaximal [Ring.IsCohenMacaulay R] {d : ℕ∞}
    (hd : ∀ m : Ideal R, m.IsMaximal → m.height = d) {I : Ideal R} (hI : I ≠ ⊤) :
    I.height + ringKrullDim (R ⧸ I) = d := by
  refine le_antisymm ((height_add_ringKrullDim_quotient_le I).trans
    ((ringKrullDim_le_iff_isMaximal_height_le _).mpr fun m hm ↦ by exact_mod_cast (hd m hm).le)) ?_
  obtain ⟨m, hm, hIm, h⟩ := exists_isMaximal_height_add_height_map_quotientMk_eq hI
  have := isPrime_map_quotientMk_of_isPrime hIm
  rw [← hd m hm, ← h, WithBot.coe_add]
  gcongr
  exact height_le_ringKrullDim_of_isPrime

end Ideal

namespace Module.IsCohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **The dimension formula in a Cohen–Macaulay local ring, for proper ideals.** For a Noetherian
local ring `R` that is Cohen–Macaulay over itself and a proper ideal `I`,
`ht I + dim (R ⧸ I) = dim R`. The case of a prime `I` is
`Module.IsCohenMacaulay.height_add_ringKrullDim_quotient`. -/
theorem height_add_ringKrullDim_quotient_of_ne_top (h : IsCohenMacaulay R R) {I : Ideal R}
    (hI : I ≠ ⊤) : I.height + ringKrullDim (R ⧸ I) = ringKrullDim R := by
  have := TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)]
  exact I.height_add_ringKrullDim_quotient_eq_of_forall_isMaximal
    (fun m hm ↦ by rw [IsLocalRing.eq_maximalIdeal hm]) hI

end Module.IsCohenMacaulay

open CategoryTheory RingTheory.Sequence in
/-- **Higher `Tor` on a component of the expected codimension.** Let `J` be an ideal of a ring `R`
such that `R ⧸ J` is Cohen–Macaulay, and `r₁, …, rₘ` a weakly regular sequence in `R`. Let `K` and
`K'` be ideals such that `V(r₁, …, rₘ) ∩ V(J) ⊆ V(K * K')`, as an inclusion of closed subschemes.
If the image of `K` in `R ⧸ J` has height at least `m`, then the support of
`Torₙ₊₁^R(R ⧸ (r₁, …, rₘ), R ⧸ J)` is contained in `V(K')`. -/
theorem TauCeti.Ring.IsCohenMacaulay.le_of_mem_support_Tor_succ {R : Type u} [CommRing R]
    {J : Ideal R} [Ring.IsCohenMacaulay (R ⧸ J)] {rs : List R} (hrs : IsWeaklyRegular R rs)
    {K K' : Ideal R} (hmul : K * K' ≤ Ideal.ofList rs ⊔ J)
    (hlen : rs.length ≤ (K.map (Ideal.Quotient.mk J)).height) {n : ℕ} {p : PrimeSpectrum R}
    (hp : p ∈ Module.support R (((Tor (ModuleCat.{u} R) (n + 1)).obj
      (.of R (R ⧸ Ideal.ofList rs))).obj (.of R (R ⧸ J)))) :
    K' ≤ p.asIdeal := by
  by_contra h
  -- `Tor` is killed by `(r₁, …, rₘ)` and by `J`, so `p` contains both
  have hrp : Ideal.ofList rs ≤ p.asIdeal := Ideal.annihilator_quotient.ge.trans <|
    (ModuleCat.annihilator_le_annihilator_Tor_left (.of R (R ⧸ Ideal.ofList rs)) _ _).trans
      (Module.annihilator_le_of_mem_support hp)
  have hJp : J ≤ p.asIdeal := Ideal.annihilator_quotient.ge.trans <|
    (ModuleCat.annihilator_le_annihilator_Tor_right _ (.of R (R ⧸ J)) _).trans
      (Module.annihilator_le_of_mem_support hp)
  obtain ⟨f, hf, hfp⟩ := not_le_iff_exists_mem_notMem.1 h
  refine ModuleCat.notMem_support_Tor_succ_quotient_ofList hrs ?_ n hp
  -- `p` is the preimage of a prime `q` of `R ⧸ J`
  let q := p.asIdeal.map (Ideal.Quotient.mk J)
  have hq : q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJp
  have hmem (r : R) : Ideal.Quotient.mk J r ∈ q ↔ r ∈ p.asIdeal := by
    rw [Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 hJp]
  have hM : Algebra.algebraMapSubmonoid (R ⧸ J) p.asIdeal.primeCompl = q.primeCompl := by
    ext b
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨?_, fun hr ↦ ⟨r, fun h ↦ hr ((hmem r).2 h), rfl⟩⟩
    rintro ⟨s, hs, hsr⟩ hr
    exact hs ((hmem s).1 (hsr ▸ hr))
  let A := Localization.AtPrime q
  let φ : R →+* A := (algebraMap (R ⧸ J) A).comp (Ideal.Quotient.mk J)
  have hreg : IsRegular A ((rs.map (Ideal.Quotient.mk J)).map (algebraMap (R ⧸ J) A)) := by
    refine (Ring.IsCohenMacaulay.isCohenMacaulay_localization q)
      |>.isRegular_localization_atPrime_of_length_le_height (List.forall_mem_map.2 fun r hr ↦
        (hmem r).2 (hrp (Ideal.subset_span hr)))
        (by rwa [List.length_map]) ?_
    rw [← Ideal.map_ofList, ← Ideal.map_ofList, Ideal.map_map, Ideal.map_map,
      Ideal.map_le_iff_le_comap]
    -- the sequence generates `K` at `q`, since `K * f` lies in `(r₁, …, rₘ) ⊔ J` and `f` is a unit
    intro k hk
    have hu : IsUnit (φ f) :=
      IsLocalization.map_units A (⟨_, fun h ↦ hfp ((hmem f).1 h)⟩ : q.primeCompl)
    have hJ : J.map φ = ⊥ := by
      rw [← Ideal.map_map, Ideal.map_quotient_self, Ideal.map_bot]
    have h := Ideal.mem_map_of_mem φ (hmul (Ideal.mul_mem_mul hk hf))
    rwa [Ideal.map_sup, hJ, sup_bot_eq, map_mul, Ideal.mul_unit_mem_iff_mem _ hu] at h
  have : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ J) p.asIdeal.primeCompl) A := by
    rw [hM]
    exact inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime q) q)
  have hloc : IsLocalizedModule p.asIdeal.primeCompl
      (IsScalarTower.toAlgHom R (R ⧸ J) A).toLinearMap :=
    isLocalizedModule_iff_isLocalization.2 this
  refine ((IsLocalizedModule.iso _
    (IsScalarTower.toAlgHom R (R ⧸ J) A).toLinearMap).isWeaklyRegular_congr rs).2 ?_
  rw [← isWeaklyRegular_map_algebraMap_iff (R ⧸ J), ← isWeaklyRegular_map_algebraMap_iff A]
  exact hreg.toIsWeaklyRegular
