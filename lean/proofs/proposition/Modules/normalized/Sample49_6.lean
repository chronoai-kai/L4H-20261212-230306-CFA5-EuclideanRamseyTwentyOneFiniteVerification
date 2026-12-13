import NatCertificate

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 20951330400 =
      [0, 3259095840, 3724680960, 7914947040, 10242872640, 13036383360, 38643564960, 38643564960, 40505905440, 48886437600, 52145533440, 55870214400, 56801384640, 61922820960, 66578672160, 82874151360, 85202076960, 88461172800, 91720268640, 105687822240, 107084577600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 6 20951330400 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 49 6 0 25607181600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 49 6 1 25607181600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 49 6 2 25607181600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 49 6 3 25607181600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 49 6 4 25607181600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 49 6 5 25607181600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 49 6 6 25607181600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 49 6 7 25607181600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 49 6 8 25607181600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 49 6 9 25607181600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 49 6 10 25607181600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 49 6 11 25607181600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 49 6 12 25607181600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 49 6 13 25607181600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 49 6 14 25607181600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 49 6 15 25607181600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 49 6 16 25607181600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 49 6 17 25607181600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 49 6 18 25607181600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 49 6 19 25607181600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 49 6 20 25607181600 = true := by
  decide +kernel

theorem exactSample_49_6 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 49 6 (by decide) 25607181600 20951330400 ?_ witnessGap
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
