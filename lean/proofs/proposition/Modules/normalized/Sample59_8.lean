import NatCertificate

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 23977633680 =
      [0, 11639628000, 11639628000, 15597101520, 15597101520, 45394549200, 45394549200, 48653645040, 60293273040, 60293273040, 63785161440, 63785161440, 81942981120, 101031971040, 101031971040, 108248540400, 108248540400, 111507636240, 123380056800, 123380056800, 130829418720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 8 23977633680 = 29797447680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 59 8 0 29797447680 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 59 8 1 29797447680 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 59 8 2 29797447680 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 59 8 3 29797447680 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 59 8 4 29797447680 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 59 8 5 29797447680 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 59 8 6 29797447680 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 59 8 7 29797447680 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 59 8 8 29797447680 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 59 8 9 29797447680 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 59 8 10 29797447680 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 59 8 11 29797447680 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 59 8 12 29797447680 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 59 8 13 29797447680 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 59 8 14 29797447680 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 59 8 15 29797447680 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 59 8 16 29797447680 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 59 8 17 29797447680 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 59 8 18 29797447680 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 59 8 19 29797447680 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 59 8 20 29797447680 = true := by
  decide +kernel

theorem exactSample_59_8 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((29797447680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 59 8 (by decide) 29797447680 23977633680 ?_ witnessGap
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
