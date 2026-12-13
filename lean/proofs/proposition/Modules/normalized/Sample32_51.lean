import NatCertificate

private theorem witnessPoints :
    intSortedPoints (32 * maximumGapScale : ℕ) 21
      (51 * (maximumGapScale / 10) : ℕ) 60526065600 =
      [0, 0, 2095133040, 2095133040, 9544494960, 9544494960, 14898723840, 14898723840, 22348085760, 22348085760, 28866277440, 28866277440, 37479602160, 37479602160, 54939044160, 54939044160, 57965347440, 57965347440, 69837768000, 71001730800, 71001730800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 32 51 60526065600 = 17459442000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 32 51 0 17459442000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 32 51 1 17459442000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 32 51 2 17459442000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 32 51 3 17459442000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 32 51 4 17459442000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 32 51 5 17459442000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 32 51 6 17459442000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 32 51 7 17459442000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 32 51 8 17459442000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 32 51 9 17459442000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 32 51 10 17459442000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 32 51 11 17459442000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 32 51 12 17459442000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 32 51 13 17459442000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 32 51 14 17459442000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 32 51 15 17459442000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 32 51 16 17459442000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 32 51 17 17459442000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 32 51 18 17459442000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 32 51 19 17459442000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 32 51 20 17459442000 = true := by
  decide +kernel

theorem exactSample_32_51 :
    ramseyMaxGap ((32 : ℕ) : ℝ) 21 (((51 : ℕ) : ℝ)/10) =
      ((17459442000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 32 51 (by decide) 17459442000 60526065600 ?_ witnessGap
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
