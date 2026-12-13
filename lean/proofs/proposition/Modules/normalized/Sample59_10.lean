import NatCertificate

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 63629966400 =
      [0, 0, 775975200, 10863652800, 15519504000, 23279256000, 26383156800, 28711082400, 31039008000, 32590958400, 34142908800, 35694859200, 62853991200, 62853991200, 71389718400, 83805321600, 92341048800, 117172255200, 120276156000, 127259932800, 131139808800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 10 63629966400 = 27159132000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 59 10 0 27159132000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 59 10 1 27159132000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 59 10 2 27159132000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 59 10 3 27159132000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 59 10 4 27159132000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 59 10 5 27159132000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 59 10 6 27159132000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 59 10 7 27159132000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 59 10 8 27159132000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 59 10 9 27159132000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 59 10 10 27159132000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 59 10 11 27159132000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 59 10 12 27159132000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 59 10 13 27159132000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 59 10 14 27159132000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 59 10 15 27159132000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 59 10 16 27159132000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 59 10 17 27159132000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 59 10 18 27159132000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 59 10 19 27159132000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 59 10 20 27159132000 = true := by
  decide +kernel

theorem exactSample_59_10 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((27159132000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 59 10 (by decide) 27159132000 63629966400 ?_ witnessGap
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
