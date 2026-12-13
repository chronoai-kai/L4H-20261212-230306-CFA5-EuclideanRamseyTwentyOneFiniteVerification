import NatCertificate

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (52 * (maximumGapScale / 10) : ℕ) 1529779680 =
      [0, 731633760, 3990729600, 9710775360, 15364308960, 19288526400, 19355038560, 24676011360, 29464886880, 31127690880, 31260715200, 37313321760, 50881802400, 51081338880, 53276240160, 53276240160, 78816909600, 81809956800, 89791416000, 91121659200, 95977046880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 52 1529779680 = 25540669440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 45 52 0 25540669440 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 45 52 1 25540669440 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 45 52 2 25540669440 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 45 52 3 25540669440 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 45 52 4 25540669440 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 45 52 5 25540669440 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 45 52 6 25540669440 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 45 52 7 25540669440 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 45 52 8 25540669440 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 45 52 9 25540669440 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 45 52 10 25540669440 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 45 52 11 25540669440 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 45 52 12 25540669440 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 45 52 13 25540669440 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 45 52 14 25540669440 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 45 52 15 25540669440 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 45 52 16 25540669440 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 45 52 17 25540669440 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 45 52 18 25540669440 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 45 52 19 25540669440 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 45 52 20 25540669440 = true := by
  decide +kernel

theorem exactSample_45_52 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((52 : ℕ) : ℝ)/10) =
      ((25540669440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 45 52 (by decide) 25540669440 1529779680 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
