import TableIntervals

def accepted14 : List (ℕ × ℤ) :=
  [(2,6983776800),
  (68,6983776800)]

def rejected14_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,27935107200),
  (3,9078909840),
  (4,8380532160),
  (5,0),
  (6,12881188320),
  (7,0),
  (8,931170240),
  (9,23279256000),
  (10,2327925600),
  (11,13967553600),
  (12,25607181600),
  (13,4655851200),
  (14,3259095840),
  (15,1681279600),
  (16,931170240),
  (17,18623404800),
  (18,5121436320),
  (19,7766806320),
  (20,0)]

def rejected14_1 : List (ℕ × ℤ) :=
  [(21,1629547920),
  (22,465585120),
  (23,17925027120),
  (24,12613124160),
  (25,0),
  (26,1280359080),
  (27,10941250320),
  (28,0),
  (29,620780160),
  (30,2327925600),
  (31,465585120),
  (32,6941450880),
  (33,8380532160),
  (34,4655851200),
  (35,0),
  (36,11639628000),
  (37,6052606560),
  (38,9354028320),
  (39,1396755360),
  (40,0)]

def rejected14_2 : List (ℕ × ℤ) :=
  [(41,12725993280),
  (42,3259095840),
  (43,5354228880),
  (44,15015120120),
  (45,0),
  (46,3682355040),
  (47,20252952720),
  (48,3724680960),
  (49,1629547920),
  (50,2327925600),
  (51,5438880720),
  (52,1862340480),
  (53,30263032800),
  (54,465585120),
  (55,14614199600),
  (56,0),
  (57,5587021440),
  (58,23279256000),
  (59,2327925600),
  (60,0)]

def rejected14_3 : List (ℕ × ℤ) :=
  [(61,25607181600),
  (62,15364308960),
  (63,0),
  (64,620780160),
  (65,0),
  (66,465585120),
  (67,4423058640),
  (69,20951330400)]

def rejected14 : List (ℕ × ℤ) := rejected14_0 ++ rejected14_1 ++ rejected14_2 ++ rejected14_3

theorem checked_keys_14 : (accepted14.map Prod.fst).toFinset ∪
    (rejected14.map Prod.fst).toFinset = Finset.range (5*14) := by
  decide +kernel

theorem period_card_14 : (tablePeriodIntervals 14 accepted14).card = 2 := by
  decide +kernel

theorem admissible_14 : ∀ entry ∈ accepted14, tableEntryAdmissible 14 entry := by
  intro entry member
  simp only [accepted14, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 14 rejected14_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 14 rejected14_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 14 rejected14_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 14 rejected14_3 = true := by
  decide +kernel

theorem checked_rejections_14 : ∀ entry ∈ rejected14,
    (((14-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((14 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 14 (by decide)
  simp only [rejected14, rejectionChecks_append,
    show (rejectionChecks 14 rejected14_0) = true from rejection_0, show (rejectionChecks 14 rejected14_1) = true from rejection_1, show (rejectionChecks 14 rejected14_2) = true from rejection_2, show (rejectionChecks 14 rejected14_3) = true from rejection_3, Bool.and_true]
