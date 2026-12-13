import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (85 * (maximumGapScale / 10) : ℕ) 75191996880 =
      [0, 4190266080, 8380532160, 17226649440, 23744841120, 28400692320, 35850054240, 64716331680, 64716331680, 70303353120, 73096863840, 81477396000, 89857928160, 95444949600, 106153407360, 107084577600, 108015747840, 109878088320, 116396280000, 120120960960, 122914471680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 85 75191996880 = 28866277440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 85 0 28866277440 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 85 1 28866277440 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 85 2 28866277440 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 85 3 28866277440 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 85 4 28866277440 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 85 5 28866277440 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 85 6 28866277440 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 85 7 28866277440 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 85 8 28866277440 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 85 9 28866277440 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 85 10 28866277440 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 85 11 28866277440 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 85 12 28866277440 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 85 13 28866277440 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 85 14 28866277440 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 85 15 28866277440 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 85 16 28866277440 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 85 17 28866277440 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 85 18 28866277440 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 85 19 28866277440 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 85 20 28866277440 = true := by
  decide +kernel

theorem exactSample_53_85 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((85 : ℕ) : ℝ)/10) =
      ((28866277440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 85 (by decide) 28866277440 75191996880 ?_ witnessGap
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
