import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1396755360 (.node 1097450640 (.node 646646000 (.node 411863760 (.leaf 105814800) .empty) (.leaf 931170240)) (.node 1263731040 (.leaf 1163962800) (.leaf 1280359080))) (.node 1629547920 (.node 1580538960 (.node 1474352880 (.leaf 1430011440) .empty) (.leaf 1596291840)) (.node 1880247600 (.leaf 1762572240) (.leaf 2017535520))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3259095840 (.node 3103900800 (.node 2752429680 (.node 2642880240 (.leaf 2560718160) .empty) (.leaf 2871108240)) (.node 3195606960 (.leaf 3133746000) (.leaf 3200897700))) (.node 3745843920 (.node 3525144480 (.leaf 3388425040) (.leaf 3724680960)) (.node 4112668560 (.leaf 3841077240) (.leaf 4296080880))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2379657280 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5664618960 (.node 5354228880 (.node 5121436320 (.node 4846317840 (.leaf 4836912080) .empty) (.leaf 5287716720)) (.node 5587021440 (.leaf 5453997120) (.leaf 5620277520))) (.node 6070513680 (.node 5819814000 (.leaf 5770805040) (.leaf 5952838320)) (.node 6750984240 (.leaf 6207801600) (.leaf 6833146320))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7914947040 (.node 7391163780 (.node 7324012080 (.node 7294166880 (.leaf 7061374320) .empty) (.leaf 7382849760)) (.node 7578691120 (.leaf 7449361920) (.leaf 7715410560))) (.node 8486346960 (.node 8031343320 (.leaf 7936110000) (.leaf 8302934640)) (.node 8792395920 (.leaf 8613324720) (.leaf 9027178160))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6942695760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4602129840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10010080080 (.node 9644263200 (.node 9477982800 (.node 9311702400 (.leaf 9176927760) .empty) (.leaf 9544494960)) (.node 9810543600 (.leaf 9777287520) (.leaf 9854885040))) (.node 11132961840 (.node 10398067680 (.node 10045894320 (.leaf 10035945920) .empty) (.leaf 10941250320)) (.node 11484432960 (.leaf 11242511280) (.leaf 11514278160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12861788940 (.node 12126376080 (.node 11768957200 (.node 11639628000 (.leaf 11581429860) .empty) (.leaf 11905676640)) (.node 12493200720 (.leaf 12221609400) (.leaf 12676613040))) (.node 13269175920 (.node 13217444240 (.leaf 12982662000) (.leaf 13226850000)) (.node 13367193840 (.leaf 13335688080) (.leaf 13501968480))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11573115840 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14588333760 (.node 14045151120 (.node 13967553600 (.node 13834529280 (.leaf 13734761040) .empty) (.leaf 14000809680)) (.node 14226212000 (.leaf 14200346160) (.leaf 14236160400))) (.node 15323227920 (.node 15131516400 (.leaf 14976321360) (.leaf 15234979760)) (.node 15704544240 (.leaf 15432777360) (.leaf 15763381920))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17417116080 (.node 16773316560 (.node 16411875480 (.node 16316642160 (.leaf 15959223280) .empty) (.leaf 16683466800)) (.node 17052055020 (.leaf 16866879120) (.leaf 17172928080))) (.node 17858514960 (.node 17525954160 (.leaf 17459442000) (.leaf 17692234560)) (.node 17967353040 (.leaf 17925027120) (.leaf 18024795360))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15829894080 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13668248880 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9036583920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19166587440 (.node 18416478080 (.node 18235417200 (.node 18191075760 (.leaf 18157819680) .empty) (.leaf 18390612240)) (.node 18701002320 (.leaf 18426426480) (.leaf 18778599840))) (.node 19894810320 (.node 19623043440 (.node 19425245840 (.leaf 19321782480) .empty) (.leaf 19732592880)) (.node 20020160160 (.leaf 19953648000) (.leaf 20149489360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21882500640 (.node 21242321100 (.node 21057145200 (.node 20963582640 (.leaf 20873732880) .empty) (.leaf 21148308720)) (.node 21649708080 (.leaf 21607382160) (.leaf 21716220240))) (.node 22215061440 (.node 22115293200 (.leaf 22048781040) (.leaf 22157619120)) (.node 22348085760 (.leaf 22244622400) (.leaf 22381341840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20602141560 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23744841120 (.node 23162859720 (.node 22968865920 (.node 22891268400 (.leaf 22616692560) .empty) (.leaf 23046463440)) (.node 23512048560 (.leaf 23356853520) (.leaf 23615511920))) (.node 24143914080 (.node 23922858960 (.leaf 23813309520) (.leaf 24085076400)) (.node 24339755440 (.leaf 24210426240) (.leaf 24369705360))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25839974160 (.node 25338574800 (.node 25063998960 (.node 24986401440 (.leaf 24792407640) .empty) (.leaf 25247411280)) (.node 25529584080 (.leaf 25432587180) (.leaf 25797648240))) (.node 26305559280 (.node 26072766720 (.leaf 25906486320) (.leaf 26239047120)) (.node 26434888480 (.leaf 26347885200) (.leaf 26571607920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24598413840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22425683280 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28001619360 (.node 27547119600 (.node 27159132000 (.node 27081534480 (.leaf 26806958640) .empty) (.leaf 27353125800)) (.node 27805778000 (.leaf 27702314640) (.leaf 27935107200))) (.node 28334180160 (.node 28222674480 (.leaf 28113125040) (.leaf 28275342480)) (.node 28530021520 (.leaf 28400692320) (.leaf 28559971440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30030240240 (.node 29528840880 (.node 29254265040 (.node 29176667520 (.leaf 28982673720) .empty) (.leaf 29437677360)) (.node 29719850160 (.leaf 29622853260) (.leaf 29987914320))) (.node 60875254440 (.node 30263032800 (.leaf 30096752400) (.leaf 60603663120)) (.node 60991650720 (.leaf 60970487760) (.leaf 61191187200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28788679920 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 62183000880 (.node 61612430880 (.node 61520724720 (.node 61515433980 (.leaf 61457235840) .empty) (.leaf 61582585680)) (.node 62073451440 (.leaf 61845223440) (.leaf 62155613520))) (.node 62698796160 (.node 62351649360 (.leaf 62336674400) (.leaf 62621198640)) (.node 62953759440 (.leaf 62836084080) (.leaf 63086783760))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 64069685680 (.node 63452600640 (.node 63345442160 (.node 63319576320 (.leaf 63286320240) .empty) (.leaf 63435972600)) (.node 63618881040 (.leaf 63552368880) (.leaf 63785161440))) (.node 64793929200 (.node 64610516880 (.leaf 64304467920) (.leaf 64716331680)) (.node 65160753840 (.leaf 65065520520) (.leaf 65181916800))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 63120039840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 61327906640 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26615949360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18054356320 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 66345879600 (.node 65802696960 (.node 65705700060 (.node 65647501920 (.leaf 65557966320) .empty) (.leaf 65710990800)) (.node 66164818720 (.leaf 66035489520) (.leaf 66263717520))) (.node 66889062240 (.node 66541915440 (.node 66526940480 (.leaf 66373266960) .empty) (.leaf 66811464720)) (.node 67026350160 (.leaf 66986059140) (.leaf 67044257280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 67975427520 (.node 67535708240 (.node 67476586320 (.node 67310305920 (.leaf 67277049840) .empty) (.leaf 67509842400)) (.node 67742634960 (.leaf 67626238680) (.leaf 67809147120))) (.node 68906597760 (.node 68494734000 (.leaf 68259951760) (.leaf 68800782960)) (.node 69239158560 (.leaf 68984195280) (.leaf 69255786600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 67144025520 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 70451493840 (.node 69948038160 (.node 69748232400 (.node 69571719360 (.leaf 69372182880) .empty) (.leaf 69901256880)) (.node 70225755600 (.leaf 69992963040) (.leaf 70355084800))) (.node 71001730800 (.node 70563533040 (.leaf 70536145680) (.leaf 70673082480)) (.node 71176325220 (.leaf 71079328320) (.leaf 71216616240))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 72450217840 (.node 71700108480 (.node 71500572000 (.node 71467315920 (.leaf 71334291600) .empty) (.leaf 71666852400)) (.node 71816504760 (.leaf 71725974320) (.leaf 71932901040))) (.node 73174461360 (.node 72708876240 (.leaf 72685000080) (.leaf 73096863840)) (.node 73446052680 (.leaf 73429424640) (.leaf 73541286000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 71234523360 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 69351019920 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 74641759920 (.node 74138304240 (.node 73938498480 (.node 73761985440 (.leaf 73640046480) .empty) (.leaf 74091522960)) (.node 74416021680 (.leaf 74183229120) (.leaf 74545350880))) (.node 75191996880 (.node 74753799120 (.leaf 74726411760) (.leaf 74863348560)) (.node 75366591300 (.leaf 75269594400) (.leaf 75406882320))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 76640483920 (.node 75890374560 (.node 75690838080 (.node 75657582000 (.leaf 75524557680) .empty) (.leaf 75857118480)) (.node 76006770840 (.leaf 75916240400) (.leaf 76123167120))) (.node 77364727440 (.node 76899142320 (.leaf 76660380720) (.leaf 77287129920)) (.node 77619690720 (.leaf 77544426960) (.leaf 77731552080))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 75424789440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 79382262960 (.node 78832026000 (.node 78281789040 (.node 78128764560 (.leaf 77830312560) .empty) (.leaf 78373495200)) (.node 79053614640 (.leaf 78916677840) (.leaf 79163164080))) (.node 79597148400 (.node 79548543360 (.leaf 79459860480) (.leaf 79556857380)) (.node 79714823760 (.leaf 79615055520) (.leaf 79847848080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 81477396000 (.node 80779018320 (.node 80106506480 (.node 80080640640 (.leaf 80047384560) .empty) (.leaf 80197036920)) (.node 80850646800 (.leaf 80830750000) (.leaf 81089408400))) (.node 81921818160 (.node 81734693040 (.leaf 81554993520) (.leaf 81809956800)) (.node 82020578640 (.leaf 81942981120) (.leaf 82201639520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 79881104160 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 77752715040 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 73562448960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 83650126560 (.node 83106943920 (.node 82563761280 (.node 82472055120 (.leaf 82330968720) .empty) (.leaf 83022292080)) (.node 83353430160 (.leaf 83243880720) (.leaf 83572529040))) (.node 83905089840 (.node 83787414480 (.node 83747123460 (.leaf 83738809440) .empty) (.leaf 83805321600)) (.node 84071370240 (.leaf 84038114160) (.leaf 84237650640))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 86000222880 (.node 85140815760 (.node 85027482540 (.node 85021016080 (.leaf 84387303000) .empty) (.leaf 85040912880)) (.node 85667662080 (.leaf 85279674480) (.leaf 85745259600))) (.node 86509296720 (.node 86210844720 (.leaf 86133247200) (.leaf 86391905600)) (.node 86662321200 (.leaf 86521234800) (.leaf 86754027360))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 84296772560 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 88427916720 (.node 87929075520 (.node 87653245680 (.node 87543696240 (.leaf 87297210000) .empty) (.leaf 87762795120)) (.node 88095355920 (.leaf 87995587680) (.leaf 88228380240))) (.node 89217748620 (.node 88577569080 (.leaf 88487038640) (.leaf 89211282160)) (.node 89331081840 (.leaf 89231178960) (.leaf 89469940560))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 90852587280 (.node 90401110800 (.node 90220049920 (.node 90190488960 (.leaf 89935525680) .empty) (.leaf 90323513280)) (.node 90699562800 (.leaf 90582171680) (.leaf 90711500880))) (.node 91733962320 (.node 91402824240 (.leaf 90944293440) (.leaf 91487476080)) (.node 91953061200 (.leaf 91843511760) (.leaf 92119341600))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 89857928160 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 87212558160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 93660206640 (.node 92767835160 (.node 92677304720 (.node 92418646320 (.leaf 92285622000) .empty) (.leaf 92737204560)) (.node 93408014700 (.leaf 93401548240) (.leaf 93421445040))) (.node 94513779360 (.node 94380755040 (.leaf 94048194240) (.leaf 94410316000)) (.node 94889828880 (.leaf 94591376880) (.leaf 94901766960))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 96033777840 (.node 95593090320 (.node 95328553320 (.node 95212157040 (.leaf 95134559520) .empty) (.leaf 95419083760)) (.node 95810766480 (.leaf 95677742160) (.leaf 95910534720))) (.node 96475888080 (.node 96309607680 (.leaf 96143327280) (.leaf 96376119840)) (.node 96693564240 (.leaf 96608912400) (.leaf 96867570800))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 95042853360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 98865209520 (.node 97695277680 (.node 97598280780 (.node 97152095040 (.leaf 96958101240) .empty) (.leaf 97611711120)) (.node 98600582080 (.leaf 98238460320) (.leaf 98781642960))) (.node 99609349840 (.node 99324825600 (.leaf 99092033040) (.leaf 99518819400)) (.node 99868008240 (.leaf 99783356400) (.leaf 100001032560))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 101057836880 (.node 100566385920 (.node 100333593360 (.node 100224043920 (.leaf 100167312960) .empty) (.leaf 100499873760)) (.node 100799178480 (.leaf 100666154160) (.leaf 100883830320))) (.node 101788546860 (.node 101342361120 (.leaf 101148367320) (.leaf 101575153680)) (.node 101885543760 (.leaf 101801977200) (.leaf 102428726400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 100100800800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 96927470640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 92185853760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 82319030640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 65381453280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 62 9 31659788160) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 30263032800 =
      [0, 0, 31659788160, 31659788160, 34686091440, 34686091440, 56801384640, 56801384640, 65181916800, 75424789440, 75424789440, 84969284400, 84969284400, 111973221360, 111973221360, 118491413040, 118491413040, 134088514560, 134088514560, 135252477360, 135252477360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 9 30263032800 = 31659788160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 62 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 62 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 62 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 62 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 62 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 62 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 62 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 62 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 62 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 62 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 62 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 62 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 62 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 62 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 62 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 62 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 62 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 62 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 62 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 62 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 62 9 20 phases = true := by
  decide +kernel

theorem exactSample_62_9 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 62 9 (by decide) 31659788160 30263032800 phases ?_ phasesBound witnessGap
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
