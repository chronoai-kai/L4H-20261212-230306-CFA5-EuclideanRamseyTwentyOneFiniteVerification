import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1435554120 (.node 698377680 (.node 310390080 (.node 268606800 (.leaf 232792560) .empty) (.leaf 451891440)) (.node 872972100 (.leaf 853572720) (.leaf 1163962800))) (.node 1862340480 (.node 1629547920 (.leaf 1460244240) (.leaf 1671873840)) (.node 2217655440 (.leaf 2124232110) (.leaf 2250328080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2971528560 (.node 2560718160 (.node 2457254800 (.leaf 2405523120) (.leaf 2508986480)) (.node 2715913200 (.leaf 2612449840) (.leaf 2793510720))) (.node 3491888400 (.node 3259095840 (.leaf 3026303280) (.leaf 3375492120)) (.node 3670959600 (.leaf 3661192080) (.leaf 3724680960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2302059760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4500656160 (.node 4064916240 (.node 3957473520 (.leaf 3872821680) (.leaf 4030986960)) (.node 4423058640 (.leaf 4248464220) (.leaf 4458872880))) (.node 4852829520 (.node 4642157520 (.leaf 4604119520) (.leaf 4811046240)) (.node 5043838800 (.leaf 4888643760) (.leaf 5063238180))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6492325840 (.node 5650510320 (.node 5587021440 (.leaf 5491165680) (.leaf 5625820200)) (.node 5862139920 (.leaf 5819814000) (.leaf 6440594160))) (.node 6750984240 (.node 6647520880 (.leaf 6595789200) (.leaf 6699252560)) (.node 6906179280 (.leaf 6802715920) (.leaf 6983776800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5354228880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3811978170 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8063087760 (.node 7861225680 (.node 7682154480 (.node 7565758200 (.leaf 7216569360) .empty) (.leaf 7851458160)) (.node 7914947040 (.leaf 7876148280) (.leaf 8002244250))) (.node 8438730300 (.node 8221253040 (.leaf 8147739600) (.leaf 8255182320)) (.node 8613324720 (.leaf 8458129680) (.leaf 8649138960))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9544494960 (.node 9078909840 (.node 9001312320 (.leaf 8794385600) (.leaf 9043095600)) (.node 9253504260 (.leaf 9234104880) (.leaf 9428098680))) (.node 9840776400 (.node 9777287520 (.leaf 9681431760) (.leaf 9816086280)) (.node 10034584560 (.leaf 10010080080) (.leaf 10052406000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8690922240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11352060720 (.node 10941250320 (.node 10786055280 (.leaf 10708457760) (.leaf 10889518640)) (.node 11096445360 (.leaf 10992982000) (.leaf 11174042880))) (.node 11872420560 (.node 11756024280 (.leaf 11406835440) (.leaf 11830094640)) (.node 12066414360 (.leaf 12041724240) (.leaf 12105213120))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12881188320 (.node 12628996380 (.node 12338005680 (.leaf 12201068880) (.leaf 12445448400)) (.node 12803590800 (.leaf 12648395760) (.leaf 12839405040))) (.node 13269175920 (.node 13191578400 (.leaf 12984651680) (.leaf 13233361680)) (.node 13443770340 (.leaf 13424370960) (.leaf 13627318320))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12192510330 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10126476360 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7161794640 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14316742440 (.node 14031042480 (.node 13967553600 (.node 13880256390 (.leaf 13871697840) .empty) (.leaf 14006352360)) (.node 14224850640 (.leaf 14200346160) (.leaf 14242672080))) (.node 15131516400 (.node 14976321360 (.leaf 14898723840) (.leaf 15079784720)) (.node 30495825360 (.leaf 30388382640) (.leaf 30580477200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 31271800560 (.node 30961410480 (.node 30782339280 (.leaf 30728617920) (.leaf 30792106800)) (.node 31176295920 (.leaf 31077806760) (.leaf 31194203040))) (.node 31737385680 (.node 31481770320 (.leaf 31426995600) (.leaf 31659788160)) (.node 31892580720 (.leaf 31840849040) (.leaf 31944312400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 30641320710 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 32358165840 (.node 32235643440 (.node 32151239120 (.leaf 32047775760) (.leaf 32202970800)) (.node 32329066770 (.leaf 32241769560) (.leaf 32330778480))) (.node 32781425040 (.node 32590958400 (.leaf 32569795440) (.leaf 32765552820)) (.node 33017744760 (.leaf 32823750960) (.leaf 33289336080))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 34578648720 (.node 34142908800 (.node 34001407440 (.leaf 33754921200) (.leaf 34048974960)) (.node 34220506320 (.leaf 34184692080) (.leaf 34453298880))) (.node 34972605360 (.node 34770743280 (.leaf 34686091440) (.leaf 34918884000)) (.node 35151676560 (.leaf 34982372880) (.leaf 35268072840))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 33580326780 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 31996044080 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 36289773520 (.node 35850054240 (.node 35462066640 (.leaf 35384469120) (.leaf 35617261680)) (.node 36134578480 (.leaf 36082846800) (.leaf 36238041840))) (.node 36519332850 (.node 36393236880 (.leaf 36341505200) (.leaf 36444968560)) (.node 36548431920 (.leaf 36521044560) (.leaf 36760061520))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 38191673520 (.node 37208010840 (.node 36971691120 (.leaf 36955818900) (.leaf 37014017040)) (.node 37770592860 (.leaf 37479602160) (.leaf 37945187280))) (.node 38768914800 (.node 38333174880 (.leaf 38239241040) (.leaf 38643564960)) (.node 38961009360 (.leaf 38876357520) (.leaf 39040681680))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 36781224480 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 39807527760 (.node 39458338920 (.node 39172638960 (.leaf 39162871440) (.leaf 39341942640)) (.node 39574735200 (.leaf 39556828080) (.leaf 39652332720))) (.node 40324844560 (.node 40052572560 (.leaf 39950784720) (.leaf 40273112880)) (.node 40480039600 (.leaf 40428307920) (.leaf 40531771280))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 41161957200 (.node 40738698000 (.node 40709598930 (.leaf 40635234640) (.leaf 40711310640)) (.node 40971490560 (.leaf 40950327600) (.leaf 41146084980))) (.node 41960858940 (.node 41398276920 (.leaf 41204283120) (.leaf 41669868240)) (.node 42397344990 (.leaf 42135453360) (.leaf 42523440960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 40583502960 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 39109150080 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 35366562000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13734761040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 43532208720 (.node 43151275440 (.node 42959180880 (.node 42939645840 (.leaf 42833831040) .empty) (.leaf 43066623600)) (.node 43299416160 (.leaf 43230947760) (.leaf 43353137520))) (.node 43842598800 (.node 43747094160 (.leaf 43648605000) (.leaf 43765001280)) (.node 44141050800 (.leaf 43997793840) (.leaf 44242838640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 44901576720 (.node 44722037360 (.node 44618574000 (.leaf 44515110640) (.leaf 44670305680)) (.node 44825500720 (.leaf 44773769040) (.leaf 44899865010))) (.node 45336351060 (.node 45140593680 (.leaf 44928964080) (.leaf 45161756640)) (.node 45394549200 (.leaf 45352223280) (.leaf 45750584880))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 44463378960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 46817170400 (.node 46325719440 (.node 46056170160 (.leaf 45898933080) (.leaf 46151125020)) (.node 46587611070 (.leaf 46480914480) (.leaf 46713707040))) (.node 47341541520 (.node 47129911920 (.leaf 47024097120) (.leaf 47256889680)) (.node 47489682240 (.leaf 47421213840) (.leaf 47543403600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 48725273520 (.node 48032864880 (.node 47937360240 (.leaf 47838871080) (.leaf 47955267360)) (.node 48331316880 (.leaf 48188059920) (.leaf 48653645040))) (.node 49015766800 (.node 48912303440 (.leaf 48808840080) (.leaf 48964035120)) (.node 49330859760 (.leaf 49119230160) (.leaf 49352022720))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 47722474800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 45860134320 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 50671180560 (.node 50089199160 (.node 49940850960 (.node 49584815280 (.leaf 49542489360) .empty) (.leaf 50050400400)) (.node 50341391100 (.leaf 50246436240) (.leaf 50515985520))) (.node 51214363200 (.node 50903973120 (.leaf 50777877150) (.leaf 51007436480)) (.node 51447155760 (.leaf 51320178000) (.leaf 51531807600))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 52223130960 (.node 52029137160 (.node 51733669680 (.leaf 51679948320) (.leaf 51912740880)) (.node 52127626320 (.leaf 52059767760) (.leaf 52145533440))) (.node 52843911120 (.node 52460488080 (.leaf 52378326000) (.leaf 52521582960)) (.node 52999106160 (.leaf 52915539600) (.leaf 53102569520))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 51611479920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 54131117040 (.node 53542288800 (.node 53309496240 (.leaf 53206032880) (.leaf 53521125840)) (.node 53775081360 (.leaf 53716883220) (.leaf 54085471440))) (.node 54706251600 (.node 54279465240 (.leaf 54240666480) (.leaf 54531657180)) (.node 54968143230 (.leaf 54861446640) (.leaf 55055440440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 56219403240 (.node 55637421840 (.node 55404629280 (.leaf 55301165920) (.leaf 55510444080)) (.node 55870214400 (.leaf 55722073680) (.leaf 56103006960))) (.node 56650754160 (.node 56317892400 (.leaf 56250033840) (.leaf 56568592080)) (.node 56711849040 (.leaf 56655889290) (.leaf 57105805680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 55094239200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 53154301200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 49526617140 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 58063365360 (.node 57711391920 (.node 57396298960 (.node 57344567280 (.leaf 57292835600) .empty) (.leaf 57499762320)) (.node 57907149300 (.leaf 57732554880) (.leaf 57965347440))) (.node 58469731320 (.node 58321383120 (.leaf 58275737520) (.leaf 58430932560)) (.node 59051712720 (.leaf 58896517680) (.leaf 59158409310))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 60293273040 (.node 59700710160 (.node 59491432000 (.leaf 59284505280) (.leaf 59594895360)) (.node 59912339760 (.leaf 59827687920) (.leaf 60060480480))) (.node 60841020240 (.node 60508158480 (.leaf 60409669320) (.leaf 60758858160)) (.node 60902115120 (.leaf 60846155370) (.leaf 61224443280))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 59170391280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 61793491760 (.node 61534833360 (.node 61379638320 (.leaf 61296071760) (.leaf 61483101680)) (.node 61638296720 (.leaf 61586565040) (.leaf 61690028400))) (.node 62097415380 (.node 61901658000 (.leaf 61845223440) (.leaf 61922820960)) (.node 62253631440 (.leaf 62155613520) (.leaf 62466003600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 63785161440 (.node 63474771360 (.node 63241978800 (.leaf 62659997400) (.leaf 63360657360)) (.node 63679346640 (.leaf 63552368880) (.leaf 63681698080))) (.node 64250746560 (.node 64017954000 (.leaf 63890976240) (.leaf 64066962960)) (.node 64910325480 (.leaf 64599935400) (.leaf 64949124240))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 62621198640 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 61282641420 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 65725099440 (.node 65472907500 (.node 65092381200 (.leaf 65036421450) (.leaf 65414709360)) (.node 65569904400 (.leaf 65486337840) (.leaf 65673367760))) (.node 65983757840 (.node 65828562800 (.leaf 65776831120) (.leaf 65880294480)) (.node 66091924080 (.leaf 66035489520) (.leaf 66113087040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 67432244880 (.node 66656269680 (.node 66345879600 (.leaf 66287681460) (.leaf 66462275880)) (.node 66850263480 (.leaf 66811464720) (.leaf 67160653560))) (.node 67975427520 (.node 67742634960 (.leaf 67550923440) (.leaf 67869612720)) (.node 68208220080 (.leaf 68081242320) (.leaf 68257229040))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 66274251120 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 69663173580 (.node 69226687530 (.node 69100591560 (.leaf 68790201480) (.leaf 69139390320)) (.node 69294585360 (.leaf 69282647280) (.leaf 69604975440))) (.node 69915365520 (.node 69760170480 (.leaf 69676603920) (.leaf 69863633840)) (.node 70018828880 (.leaf 69967097200) (.leaf 70070560560))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 70914433590 (.node 70464517200 (.node 70282190160 (.leaf 70225755600) (.leaf 70303353120)) (.node 70536145680 (.leaf 70477947540) (.leaf 70846535760))) (.node 71741189520 (.node 71040529560 (.leaf 71001730800) (.leaf 71350919640)) (.node 72059878800 (.leaf 71932901040) (.leaf 72165693600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 70174023920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 68441012640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 65031286320 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 57189372240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 42626904320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 9 26072766720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 65880294480 =
      [0, 6518191680, 6518191680, 11639628000, 11639628000, 23279256000, 23279256000, 35850054240, 35850054240, 44230586400, 44230586400, 45161756640, 45161756640, 46092926880, 48420852480, 48420852480, 74493619200, 74493619200, 87995587680, 99635215680, 99635215680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 9 65880294480 = 26072766720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 9 20 phases = true := by
  decide +kernel

theorem exactSample_49_9 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((26072766720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 9 (by decide) 26072766720 65880294480 phases ?_ phasesBound witnessGap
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
