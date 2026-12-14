import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 872972100 (.node 698377680 (.node 620780160 (.node 299304720 (.leaf 232792560) .empty) (.leaf 631865520)) (.node 780539760 (.leaf 740703600) (.leaf 869909040))) (.node 1296987120 (.node 1163962800 (.node 1125164040 (.leaf 957036080) .empty) (.leaf 1267426160)) (.node 1629547920 (.leaf 1460244240) (.leaf 1928852640))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2715913200 (.node 2327925600 (.node 2179784880 (.node 2130947280 (.leaf 1987690320) .empty) (.leaf 2250328080)) (.node 2586584000 (.leaf 2502520020) (.leaf 2593974240))) (.node 3233230000 (.node 2779817040 (.leaf 2754711960) (.leaf 3225839760)) (.node 3491888400 (.leaf 3259095840) (.leaf 3558400560))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1939938000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4423058640 (.node 4132067940 (.node 3957473520 (.node 3905741840 (.leaf 3890961360) .empty) (.leaf 3999799440)) (.node 4223522160 (.leaf 4216131920) (.leaf 4384259880))) (.node 4888643760 (.node 4719340080 (.leaf 4556082960) (.leaf 4779094320)) (.node 5199033840 (.leaf 5103529200) (.leaf 5246786160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6013807800 (.node 5746300560 (.node 5509423920 (.node 5438880720 (.leaf 5390043120) .empty) (.leaf 5587021440)) (.node 5853070080 (.leaf 5761615860) (.leaf 5975009040))) (.node 6518191680 (.node 6158421360 (.leaf 6038912880) (.leaf 6492325840)) (.node 6954677730 (.leaf 6750984240) (.leaf 7138971840))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5325129810 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3879876000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7815178800 (.node 7482618000 (.node 7363596240 (.node 7216569360 (.leaf 7164837680) .empty) (.leaf 7391163780)) (.node 7682154480 (.leaf 7643355720) (.leaf 7811483680))) (.node 8362625040 (.node 8147739600 (.node 8038190160 (.leaf 7978435920) .empty) (.leaf 8219368080)) (.node 8505882000 (.leaf 8458129680) (.leaf 8584225650))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10037467440 (.node 9417517200 (.node 9112165920 (.node 9020711700 (.leaf 8846117280) .empty) (.leaf 9272903640)) (.node 9777287520 (.leaf 9441031600) (.leaf 10010080080))) (.node 10409153040 (.node 10165275120 (.leaf 10126476360) (.leaf 10213773570)) (.node 10475665200 (.leaf 10423933520) (.leaf 10650259620))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8697976560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11739396240 (.node 11406835440 (.node 11070579520 (.node 10941250320 (.leaf 10902451560) .empty) (.leaf 11074274640)) (.node 11621720880 (.leaf 11478463920) (.leaf 11717225520))) (.node 12036744720 (.node 11872420560 (.leaf 11843321490) (.leaf 11957072400)) (.node 12239987760 (.leaf 12105213120) (.leaf 12371261760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13857283440 (.node 13396153680 (.node 13036383360 (.node 12676613040 (.leaf 12531999480) .empty) (.leaf 13296563280)) (.node 13668248880 (.leaf 13424370960) (.leaf 13683029360))) (.node 14594302800 (.node 14333370480 (.leaf 14200346160) (.leaf 14355541200)) (.node 14737559760 (.leaf 14665931280) (.leaf 14880816720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12389737360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10741713840 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7150057200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 32616824240 (.node 15648833200 (.node 15216168240 (.node 15131516400 (.leaf 14998492080) .empty) (.leaf 15295840560)) (.node 15935708880 (.leaf 15907491600) (.leaf 16295479200))) (.node 33289336080 (.node 33095342280 (.node 32823750960 (.leaf 32624214480) .empty) (.leaf 33134141040)) (.node 33347534220 (.leaf 33338345040) (.leaf 33522128640))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 34453298880 (.node 33910116240 (.node 33809695920 (.node 33719106960 (.leaf 33599726160) .empty) (.leaf 33862363920)) (.node 34104110040 (.leaf 33921201600) (.leaf 34389810000))) (.node 34841286480 (.node 34686091440 (.leaf 34582628080) (.leaf 34802487720)) (.node 35069514480 (.leaf 34977082140) (.leaf 35109350640))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 33575850000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 36082846800 (.node 35733657960 (.node 35550749520 (.node 35229274080 (.leaf 35218188720) .empty) (.leaf 35617261680)) (.node 35875920080 (.leaf 35828891280) (.leaf 35883310320))) (.node 36691688880 (.node 36548431920 (.leaf 36170144010) (.leaf 36606630060)) (.node 36834945840 (.leaf 36781224480) (.leaf 36858822000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 37845419040 (.node 37648905840 (.node 37180297440 (.node 37169212080 (.leaf 37068791760) .empty) (.leaf 37363205880)) (.node 37799691930 (.leaf 37712394720) (.leaf 37841723920))) (.node 38368446480 (.node 38214736560 (.leaf 38100382320) (.leaf 38236177980)) (.node 38488369920 (.leaf 38477284560) (.leaf 38809845360))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 36978202800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 35151676560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 39807527760 (.node 39142406160 (.node 39087987120 (.node 39068069040 (.leaf 38992753800) .empty) (.leaf 39135015920)) (.node 39429239850 (.leaf 39341942640) (.leaf 39474966960))) (.node 40094041680 (.node 39865725900 (.leaf 39832032240) (.leaf 39950784720)) (.node 40428307920 (.leaf 40117917840) (.leaf 40583502960))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 41747465760 (.node 41104514880 (.node 41067346320 (.node 41058787770 (.leaf 40971490560) .empty) (.leaf 41100819760)) (.node 41495273820 (.leaf 41359478160) (.leaf 41627542320))) (.node 42327164880 (.node 42135453360 (.leaf 42083721680) (.leaf 42251849640)) (.node 42394111760 (.leaf 42347082960) (.leaf 42401502000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 40622301720 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 43881397560 (.node 43353137520 (.node 43066623600 (.node 42734062800 (.leaf 42688335690) .empty) (.leaf 43209880560)) (.node 43713269600 (.leaf 43377013680) (.leaf 43842598800))) (.node 44363610720 (.node 44326442160 (.leaf 44230586400) (.leaf 44359915600)) (.node 45006561600 (.leaf 44708423760) (.leaf 45032427440))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 46182462480 (.node 45660597840 (.node 45510945480 (.node 45394549200 (.leaf 45342817520) .empty) (.leaf 45606178800)) (.node 45993158640 (.leaf 45860134320) (.leaf 46015329360))) (.node 46658280240 (.node 46468976400 (.leaf 46325719440) (.leaf 46636109520)) (.node 46990841040 (.leaf 46791304560) (.leaf 47045260080))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 45161756640 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 42601038480 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 38876357520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14976321360 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 48291523280 (.node 47622706560 (.node 47489682240 (.node 47256889680 (.leaf 47140493400) .empty) (.leaf 47619011440)) (.node 48265657440 (.leaf 47644877280) (.leaf 48287828160))) (.node 48865274640 (.node 48770041320 (.node 48420852480 (.leaf 48324996720) .empty) (.leaf 48808840080)) (.node 48938169280 (.leaf 48919693680) (.leaf 49119230160))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 50567717200 (.node 50249936880 (.node 49917376080 (.node 49584815280 (.leaf 49441558320) .empty) (.leaf 50050400400)) (.node 50399589240 (.leaf 50304355920) (.leaf 50515985520))) (.node 51291960720 (.node 51023896560 (.leaf 50903973120) (.leaf 51202110960)) (.node 51550619120 (.leaf 51546924000) (.leaf 51584092560))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 49274425200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 52819406640 (.node 52533521040 (.node 52067935920 (.node 52029137160 (.leaf 51679948320) .empty) (.leaf 52197265120)) (.node 52700654160 (.leaf 52557397200) (.leaf 52785712980))) (.node 53309496240 (.node 53176471920 (.leaf 52843911120) (.leaf 53222199030)) (.node 53516422960 (.leaf 53509032720) (.leaf 53563451760))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 54809714960 (.node 54282992400 (.node 54163068960 (.node 53775081360 (.leaf 53658685080) .empty) (.leaf 54174154320)) (.node 54551056560 (.leaf 54415260900) (.leaf 54806019840))) (.node 55327031760 (.node 54939044160 (.leaf 54851746950) (.leaf 55288233000)) (.node 55482226800 (.leaf 55471141440) (.leaf 55582647120))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 53583369840 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 51592651110 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 56768128560 (.node 56103006960 (.node 55959750000 (.node 55816493040 (.leaf 55792616880) .empty) (.leaf 56044808820)) (.node 56481294870 (.leaf 56435567760) (.leaf 56568592080))) (.node 57034177200 (.node 56842465680 (.node 56822547600 (.leaf 56775518800) .empty) (.leaf 56917780920)) (.node 57422164800 (.leaf 57100689360) (.leaf 57433250160))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 58547328840 (.node 58068810800 (.node 57695798160 (.node 57674356740 (.leaf 57542088240) .empty) (.leaf 57810152400)) (.node 58198140000 (.leaf 58110842790) (.leaf 58261628880))) (.node 58932331920 (.node 58741322640 (.leaf 58730237280) (.leaf 58841742960)) (.node 59075588880 (.leaf 59051712720) (.leaf 59129310240))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 57499762320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 60176876760 (.node 59827687920 (.node 59478499080 (.node 59362102800 (.leaf 59313093840) .empty) (.leaf 59517297840)) (.node 60034614640 (.leaf 60027224400) (.leaf 60081643440))) (.node 60692346000 (.node 60359785200 (.leaf 60293273040) (.leaf 60681260640)) (.node 60801184080 (.leaf 60758858160) (.leaf 60841020240))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 62191427760 (.node 61520724720 (.node 61327906640 (.node 61224443280 (.leaf 61185644520) .empty) (.leaf 61457235840)) (.node 62000418480 (.leaf 61989333120) (.leaf 62048170800))) (.node 62388406080 (.node 62310808560 (.leaf 62240265360) (.leaf 62334684720)) (.node 62621198640 (.leaf 62563000500) (.leaf 62647064480))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 60933452580 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 59303904660 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 55673236080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 63951441840 (.node 63319576320 (.node 63286320240 (.node 62840297520 (.leaf 62815192440) .empty) (.leaf 63293710480)) (.node 63618881040 (.leaf 63552368880) (.leaf 63940356480))) (.node 64192548420 (.node 64100116080 (.node 64060279920 (.leaf 64017954000) .empty) (.leaf 64189485360)) (.node 64284002640 (.leaf 64276612400) (.leaf 64444740360))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 65499361200 (.node 65248428960 (.node 64949124240 (.node 64779820560 (.leaf 64616563440) .empty) (.leaf 65164009680)) (.node 65307266640 (.leaf 65259514320) (.leaf 65450523600))) (.node 65822096340 (.node 65647501920 (.leaf 65569904400) (.leaf 65806781040)) (.node 65913550560 (.leaf 65906160320) (.leaf 66035489520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 64483539120 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 67225318160 (.node 66811464720 (.node 66552806320 (.node 66545416080 (.leaf 66099393360) .empty) (.leaf 66578672160)) (.node 67199452320 (.leaf 67015158210) (.leaf 67210537680))) (.node 67703836200 (.node 67451644260 (.leaf 67277049840) (.leaf 67543098480)) (.node 67875659280 (.leaf 67742634960) (.leaf 68038916400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 69081192180 (.node 68644706130 (.node 68518610160 (.node 68423105520 (.leaf 68208220080) .empty) (.leaf 68566362480)) (.node 68829000240 (.leaf 68758457040) (.leaf 68906597760))) (.node 69501512080 (.node 69333384120 (.leaf 69172646400) (.leaf 69477997680)) (.node 69837768000 (.leaf 69811902160) (.leaf 70070560560))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 68098670640 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 66074288280 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 71001730800 (.node 70683172560 (.node 70484414000 (.node 70469633520 (.leaf 70274254050) .empty) (.leaf 70536145680)) (.node 70802194320 (.leaf 70710740100) (.leaf 70962932040))) (.node 71357766480 (.node 71134755120 (.leaf 71131060000) (.leaf 71298012240)) (.node 71538944400 (.leaf 71467315920) (.leaf 71682201360))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 72340288020 (.node 71932901040 (.node 71825458320 (.node 71816504760 (.leaf 71799876720) .empty) (.leaf 71903801970)) (.node 72165693600 (.leaf 72017552880) (.leaf 72300468240))) (.node 72737093520 (.node 72450217840 (.leaf 72431742240) (.leaf 72592479960)) (.node 73096863840 (.leaf 72760607920) (.leaf 73357043760))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 71777706000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 74393850960 (.node 73795241520 (.node 73728729360 (.node 73533349890 (.leaf 73484851440) .empty) (.leaf 73743509840)) (.node 74222027880 (.leaf 74061290160) (.leaf 74260826640))) (.node 74798040240 (.node 74654783280 (.leaf 74416021680) (.leaf 74726411760)) (.node 75036801840 (.leaf 74941297200) (.leaf 75058972560))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 77002605680 (.node 75996189360 (.node 75709313680 (.node 75356321040 (.leaf 75276648720) .empty) (.leaf 75967972080)) (.node 76715730000 (.leaf 76355959680) (.leaf 76743947280))) (.node 77652946800 (.node 77355598320 (.leaf 77176859760) (.leaf 77519922480)) (.node 77913879120 (.leaf 77675117520) (.leaf 77985507600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 75191996880 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 73456634160 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 70097947920 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 62776393680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 47101694640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 129 29331862560) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (129 * (maximumGapScale / 10) : ℕ) 16295479200 =
      [0, 0, 11872420560, 11872420560, 18390612240, 18390612240, 31426995600, 31426995600, 41902660800, 45161756640, 45161756640, 50981570640, 50981570640, 54939044160, 54939044160, 71234523360, 71234523360, 77054337360, 77054337360, 94048194240, 94048194240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 129 16295479200 = 29331862560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 129 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 129 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 129 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 129 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 129 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 129 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 129 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 129 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 129 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 129 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 129 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 129 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 129 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 129 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 129 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 129 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 129 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 129 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 129 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 129 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 129 20 phases = true := by
  decide +kernel

theorem exactSample_53_129 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((129 : ℕ) : ℝ)/10) =
      ((29331862560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 129 (by decide) 29331862560 16295479200 phases ?_ phasesBound witnessGap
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
