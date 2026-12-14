import Mathlib

/-!
# Polynomial certificates for Theorem 1.7(c), `k ≡ 1 (mod 4)` (Proposition `p:famall`(a))

Each inequality in `j` and `m` is reduced to a quotient of two polynomials in `J, t ≥ 0`
(`j = j0 + J`, `m = 3j + t`) with positive coefficients. With `y = j(2j+1)/(m+1)`:

* `certA` (no `Y` index, Lemma `l:famy0all`, with `s = 4/3`);
* `certB` (`σ = -1`, `s = 3/2`, no penalty), `j ≥ 7`;
* `certC` (`σ = +1`, `s = 2`, with the penalty), `j ≥ 17`.

`Vt` is the bound `V_σ(s, w)` of Lemma `l:famtest` written with `τ = (1+s)/x`, the values `ρ1`, `ρ2`
of `r` on the class of `u0` and on its partners, and `R = ∑ r`.
-/

namespace Plane26
namespace Cert17

/-- The bound of Lemma `l:famtest`. -/
noncomputable def Vt (θ k s τ ρ1 ρ2 x R : ℝ) : ℝ :=
  1 + θ / k + s ^ 2 * (k + θ) / (2 * k) - 2 * s - 2 * τ * (θ * (1 + s) + ρ1 + ρ2 * s) +
    τ ^ 2 * (θ * x + R)

/-- Lemma `l:famy0all` for `j ≥ 7`, `m ≥ 3j`, with `s = 4/3` and `k = κ`. -/
theorem certA (J t : ℕ) (θ κ x : ℝ) (hθ : θ = (2 * J + 13) / (3 * J + t + 23)) (hκ : κ = (2 * J + 13)) (hx : x = (14 * J + 4 * t + 101)) :
    θ * (2 + 2 * κ + (4 / 3) ^ 2) ≤ (4 / 3) ^ 2 * κ ∧
      Vt θ κ (4 / 3) ((1 + 4 / 3) / x) (-κ) (-κ) x (-κ * x) < 0 := by
  subst hθ hκ hx
  constructor
  · rw [← sub_nonneg]
    convert (show (0 : ℝ) ≤ (24 * J ^ 2 + 32 * J * t + 356 * J + 208 * t + 1300) / (27 * J + 9 * t + 207) by positivity) using 1
    field_simp
    ring
  · rw [← neg_pos]
    convert (show (0 : ℝ) < (84 * J * t + 70 * J + 28 * t ^ 2 + 646 * t + 530) / (378 * J ^ 2 + 234 * J * t + 5625 * J + 36 * t ^ 2 + 1737 * t + 20907) by positivity) using 1
    unfold Vt
    field_simp
    ring

/-- `σ = -1`, `s = 3/2`, `j ≥ 7`, `m ≥ 3j`, `y = j(2j+1)/(m+1)`. -/
theorem certB (J t : ℕ) (θ k y x M κ j mm : ℝ) (hθ : θ = (2 * J + 13) / (3 * J + t + 23)) (hk : k = (8 * J ^ 2 + 2 * J * t + 112 * J + 13 * t + 391) / (3 * J + t + 22)) (hy : y = (2 * J ^ 2 + 29 * J + 105) / (3 * J + t + 22)) (hx : x = (40 * J ^ 2 + 26 * J * t + 582 * J + 4 * t ^ 2 + 189 * t + 2117) / (3 * J + t + 22)) (hM : M = (4 * J + t + 29)) (hκ : κ = (2 * J + 13)) (hj : j = (J + 7)) (hmm : mm = (3 * J + t + 23)) :
    θ * (2 + 2 * k + (3 / 2) ^ 2) ≤ (3 / 2) ^ 2 * k ∧ Vt θ k (3 / 2) ((1 + (3 / 2)) / x) (-κ - y) (-κ + y) x (2 * M * (-κ + y) + (x - 2 * M) * (-κ - y)) < 0 := by
  subst hθ hk hy hx hM hκ hj hmm
  constructor
  · rw [← sub_nonneg]
    convert (show (0 : ℝ) ≤ (88 * J ^ 3 + 94 * J ^ 2 * t + 1954 * J ^ 2 + 18 * J * t ^ 2 + 1323 * J * t + 14426 * J + 117 * t ^ 2 + 4637 * t + 35411) / (36 * J ^ 2 + 24 * J * t + 540 * J + 4 * t ^ 2 + 180 * t + 2024) by positivity) using 1
    field_simp
    ring
  · rw [← neg_pos]
    convert (show (0 : ℝ) < (21600 * J ^ 5 * t + 33600 * J ^ 5 + 27192 * J ^ 4 * t ^ 2 + 818128 * J ^ 4 * t + 1216888 * J ^ 4 + 13000 * J ^ 3 * t ^ 3 + 796204 * J ^ 3 * t ^ 2 + 12362596 * J ^ 3 * t + 17623576 * J ^ 3 + 2784 * J ^ 2 * t ^ 4 + 279756 * J ^ 2 * t ^ 3 + 8732706 * J ^ 2 * t ^ 2 + 93175600 * J ^ 2 * t + 127578130 * J ^ 2 + 224 * J * t ^ 5 + 38896 * J * t ^ 4 + 2003494 * J * t ^ 3 + 42519261 * J * t ^ 2 + 350317263 * J * t + 461629616 * J + 1456 * t ^ 5 + 135312 * t ^ 4 + 4774321 * t ^ 3 + 77541088 * t ^ 2 + 525692154 * t + 667932499) / (76800 * J ^ 6 + 125440 * J ^ 5 * t + 3342080 * J ^ 5 + 81088 * J ^ 4 * t ^ 2 + 4530752 * J ^ 4 * t + 60577152 * J ^ 4 + 25920 * J ^ 3 * t ^ 3 + 2328608 * J ^ 3 * t ^ 2 + 65425792 * J ^ 3 * t + 585388512 * J ^ 3 + 4096 * J ^ 2 * t ^ 4 + 552416 * J ^ 2 * t ^ 3 + 25056880 * J ^ 2 * t ^ 2 + 472145200 * J ^ 2 * t + 3180851872 * J ^ 2 + 256 * J * t ^ 5 + 56960 * J * t ^ 4 + 3918704 * J * t ^ 3 + 119734392 * J * t ^ 2 + 1702719120 * J * t + 9214660936 * J + 1664 * t ^ 5 + 197312 * t ^ 4 + 9251624 * t ^ 3 + 214372376 * t ^ 2 + 2454899480 * t + 11118297704) by positivity) using 1
    unfold Vt
    field_simp
    ring

/-- `σ = +1`, `s = 2`, `j ≥ 17`, `m ≥ 3j`, `y = j(2j+1)/(m+1)`, with the penalty. -/
theorem certC (J t : ℕ) (θ k y x M κ j mm : ℝ) (hθ : θ = (2 * J + 33) / (3 * J + t + 53)) (hk : k = (4 * J ^ 2 + 2 * J * t + 134 * J + 33 * t + 1121) / (3 * J + t + 52)) (hy : y = (2 * J ^ 2 + 69 * J + 595) / (3 * J + t + 52)) (hx : x = (40 * J ^ 2 + 26 * J * t + 1382 * J + 4 * t ^ 2 + 449 * t + 11937) / (3 * J + t + 52)) (hM : M = (4 * J + t + 69)) (hκ : κ = (2 * J + 33)) (hj : j = (J + 17)) (hmm : mm = (3 * J + t + 53)) :
    θ * (2 + 2 * k + 2 ^ 2) ≤ 2 ^ 2 * k ∧ 1 ≤ k ∧ 1 ≤ (1 + 2) / x * (2 * M) ∧
      0 ≤ (M - j) * ((1 + 2) / x * (2 * M) - 1) - (1 + (1 + 2) / x * (2 * M)) ∧
      Vt θ k 2 ((1 + 2) / x) (-κ + y) (-κ - y) x (2 * M * (-κ + y) + (x - 2 * M) * (-κ - y)) < 2 * y * ((M - j) * ((1 + 2) / x * (2 * M) - 1) - (1 + (1 + 2) / x * (2 * M))) ^ 2 /
        (mm * M * (y + 1)) := by
  subst hθ hk hy hx hM hκ hj hmm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← sub_nonneg]
    convert (show (0 : ℝ) ≤ (32 * J ^ 3 + 32 * J ^ 2 * t + 1620 * J ^ 2 + 8 * J * t ^ 2 + 1080 * J * t + 27314 * J + 132 * t ^ 2 + 9104 * t + 153370) / (9 * J ^ 2 + 6 * J * t + 315 * J + t ^ 2 + 105 * t + 2756) by positivity) using 1
    field_simp
    ring
  · rw [← sub_nonneg]
    convert (show (0 : ℝ) ≤ (4 * J ^ 2 + 2 * J * t + 131 * J + 32 * t + 1069) / (3 * J + t + 52) by positivity) using 1
    field_simp
    ring
  · rw [← sub_nonneg]
    convert (show (0 : ℝ) ≤ (8 * J + 2 * t + 139) / (10 * J + 4 * t + 173) by positivity) using 1
    field_simp
    ring
  · convert (show (0 : ℝ) ≤ (24 * J ^ 2 + 14 * J * t + 805 * J + 2 * t ^ 2 + 233 * t + 6743) / (10 * J + 4 * t + 173) by positivity) using 1
    field_simp
    ring
  · rw [← sub_pos]
    convert (show (0 : ℝ) < (2112 * J ^ 8 + 8864 * J ^ 7 * t + 256576 * J ^ 7 + 10112 * J ^ 6 * t ^ 2 + 1020720 * J ^ 6 * t + 13413136 * J ^ 6 + 4960 * J ^ 5 * t ^ 3 + 1021888 * J ^ 5 * t ^ 2 + 50291056 * J ^ 5 * t + 392046672 * J ^ 5 + 1120 * J ^ 4 * t ^ 4 + 423904 * J ^ 4 * t ^ 3 + 43019128 * J ^ 4 * t ^ 2 + 1374125212 * J ^ 4 * t + 6949804364 * J ^ 4 + 96 * J ^ 3 * t ^ 5 + 78016 * J ^ 3 * t ^ 4 + 14491784 * J ^ 3 * t ^ 3 + 965647600 * J ^ 3 * t ^ 2 + 22483750938 * J ^ 3 * t + 75443939354 * J ^ 3 + 5296 * J ^ 2 * t ^ 5 + 2036920 * J ^ 2 * t ^ 4 + 247714424 * J ^ 2 * t ^ 3 + 12189747434 * J ^ 2 * t ^ 2 + 220262291918 * J ^ 2 * t + 476681697844 * J ^ 2 + 32 * J * t ^ 6 + 96760 * J * t ^ 5 + 23624944 * J * t ^ 4 + 2117152596 * J * t ^ 3 + 82046870660 * J * t ^ 2 + 1195988827040 * J * t + 1503833349376 * J + 528 * t ^ 6 + 585932 * t ^ 5 + 102703028 * t ^ 4 + 7237864814 * t ^ 3 + 230041593952 * t ^ 2 + 2776014689002 * t + 1445591530792) / (9600 * J ^ 8 + 18080 * J ^ 7 * t + 1334560 * J ^ 7 + 13456 * J ^ 6 * t ^ 2 + 2205824 * J ^ 6 * t + 81151824 * J ^ 6 + 4944 * J ^ 5 * t ^ 3 + 1414440 * J ^ 5 * t ^ 2 + 115301832 * J ^ 5 * t + 2819265456 * J ^ 5 + 896 * J ^ 4 * t ^ 4 + 437536 * J ^ 4 * t ^ 3 + 61916508 * J ^ 4 * t ^ 2 + 3347343272 * J ^ 4 * t + 61202544364 * J ^ 4 + 64 * J ^ 3 * t ^ 5 + 65032 * J ^ 3 * t ^ 4 + 15469600 * J ^ 3 * t ^ 3 + 1444766098 * J ^ 3 * t ^ 2 + 58289204116 * J ^ 3 * t + 850156688026 * J ^ 3 + 3808 * J ^ 2 * t ^ 5 + 1763260 * J ^ 2 * t ^ 4 + 273155608 * J ^ 2 * t ^ 3 + 18953393068 * J ^ 2 * t ^ 2 + 608837084656 * J ^ 2 * t + 7379461597600 * J ^ 2 + 32 * J * t ^ 6 + 73872 * J * t ^ 5 + 21175102 * J * t ^ 4 + 2408962943 * J * t ^ 3 + 132542727975 * J * t ^ 2 + 3531966487457 * J * t + 36595580596907 * J + 528 * t ^ 6 + 469640 * t ^ 5 + 95061721 * t ^ 4 + 8488872498 * t ^ 3 + 386010360064 * t ^ 2 + 8778722706278 * t + 79382918176311) by positivity) using 1
    unfold Vt
    field_simp
    ring

end Cert17
end Plane26
