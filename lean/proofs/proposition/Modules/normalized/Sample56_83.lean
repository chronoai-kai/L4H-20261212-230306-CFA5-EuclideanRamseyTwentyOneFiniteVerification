import NatCertificate

private theorem witnessPoints :
    intSortedPoints (56 * maximumGapScale : ℕ) 21
      (83 * (maximumGapScale / 10) : ℕ) 23977633680 =
      [0, 0, 4655851200, 5121436320, 5121436320, 5587021440, 5587021440, 14898723840, 14898723840, 44230586400, 44230586400, 48886437600, 48886437600, 58663725120, 58663725120, 73096863840, 73096863840, 87064417440, 87064417440, 116396280000, 116396280000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 56 83 23977633680 = 29331862560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 56 83 0 29331862560 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 56 83 1 29331862560 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 56 83 2 29331862560 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 56 83 3 29331862560 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 56 83 4 29331862560 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 56 83 5 29331862560 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 56 83 6 29331862560 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 56 83 7 29331862560 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 56 83 8 29331862560 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 56 83 9 29331862560 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 56 83 10 29331862560 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 56 83 11 29331862560 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 56 83 12 29331862560 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 56 83 13 29331862560 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 56 83 14 29331862560 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 56 83 15 29331862560 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 56 83 16 29331862560 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 56 83 17 29331862560 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 56 83 18 29331862560 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 56 83 19 29331862560 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 56 83 20 29331862560 = true := by
  decide +kernel

theorem exactSample_56_83 :
    ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((83 : ℕ) : ℝ)/10) =
      ((29331862560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 56 83 (by decide) 29331862560 23977633680 ?_ witnessGap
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
