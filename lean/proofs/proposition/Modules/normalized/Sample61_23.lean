import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (23 * (maximumGapScale / 10) : ℕ) 29564655120 =
      [0, 2327925600, 2327925600, 5121436320, 5121436320, 10242872640, 10242872640, 20951330400, 20951330400, 55870214400, 55870214400, 61457235840, 61457235840, 80080640640, 80080640640, 98704045440, 98704045440, 107084577600, 107084577600, 130829418720, 130829418720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 23 29564655120 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 23 0 34918884000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 23 1 34918884000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 23 2 34918884000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 23 3 34918884000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 23 4 34918884000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 23 5 34918884000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 23 6 34918884000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 23 7 34918884000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 23 8 34918884000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 23 9 34918884000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 23 10 34918884000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 23 11 34918884000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 23 12 34918884000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 23 13 34918884000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 23 14 34918884000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 23 15 34918884000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 23 16 34918884000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 23 17 34918884000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 23 18 34918884000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 23 19 34918884000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 23 20 34918884000 = true := by
  decide +kernel

theorem exactSample_61_23 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((23 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 23 (by decide) 34918884000 29564655120 ?_ witnessGap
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
