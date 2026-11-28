import CYClosedAudit
import Mathlib.Tactic.FinCases
import CY34Seed000
import CY34Seed001
import CY34Seed002
import CY34Seed003
import CY34Seed004
import CY34Seed005
import CY34Seed006
import CY34Seed007
import CY34Seed008
import CY34Seed009
import CY34Seed010
import CY34Seed011
import CY34Seed012
import CY34Seed013
import CY34Seed014
import CY34Seed015
import CY34Seed016
import CY34Seed017
import CY34Seed019
import CY34Seed020
import CY34Seed021
import CY34Seed022
import CY34Seed023
import CY34Seed024
import CY34Seed025
import CY34Seed026
import CY34Seed027
import CY34Seed028
import CY34Seed029
import CY34Seed030
import CY34Seed031
import CY34Seed032
import CY34Seed033
import CY34Seed034
import CY34Seed035
import CY34Seed036
import CY34Seed037
import CY34Seed038
import CY34Seed039
import CY34Seed040
import CY34Seed041
import CY34Seed042
import CY34Seed043
import CY34Seed044
import CY34Seed045
import CY34Seed046
import CY34Seed047
import CY34Seed048
import CY34Seed049
import CY34Seed050
import CY34Seed051
import CY34Seed052
import CY34Seed053
import CY34Seed054
import CY34Seed055
import CY34Seed056
import CY34Seed057
import CY34Seed058
import CY34Seed059
import CY34Seed060
import CY34Seed061
import CY34Seed062
import CY34Seed063
import CY34Seed064
import CY34Seed065
import CY34Seed066
import CY34Seed067
import CY34Seed068
import CY34Seed069
import CY34Seed070
import CY34Seed071
import CY34Seed072
import CY34Seed073
import CY34Seed074
import CY34Seed075
import CY34Seed076
import CY34Seed077
import CY34Seed078
import CY34Seed079
import CY34Seed080
import CY34Seed081
import CY34Seed082
import CY34Seed083
import CY34Seed084
import CY34Seed085
import CY34Seed086
import CY34Seed087
import CY34Seed088
import CY34Seed089
import CY34Seed090
import CY34Seed091
import CY34Seed092
import CY34Seed093
import CY34Seed094
import CY34Seed095
import CY34Seed096
import CY34Seed097
import CY34Seed098
import CY34Seed099
import CY34Seed100
import CY34Seed101
import CY34Seed102
import CY34Seed103
import CY34Seed104
import CY34Seed105
import CY34Seed106
import CY34Seed107
import CY34Seed108
import CY34Seed109
import CY34Seed110
import CY34Seed111
import CY34Seed112
import CY34Seed113
import CY34Seed114
import CY34Seed115
import CY34Seed116
import CY34Seed117
import CY34Seed118
import CY34Seed119
import CY34Seed120
import CY34Seed121
import CY34Seed122
import CY34Seed123
import CY34Seed124
import CY34Seed125
import CY34Seed126
import CY34Seed127
import CY34Seed128
import CY34Seed129
import CY34Seed130
import CY34Seed131
import CY34Seed132
import CY34Seed133
import CY34Seed134
import CY34Seed135
import CY34Seed136
import CY34Seed137
import CY34Seed138
import CY34Seed139
import CY34Seed140
import CY34Seed141
import CY34Seed142
import CY34Seed143
import CY34Seed144
import CY34Seed145
import CY34Seed146
import CY34Seed147
import CY34Seed148
import CY34Seed149
import CY34Seed150
import CY34Seed151
import CY34Seed152
import CY34Seed153
import CY34Seed154
import CY34Seed156
import CY34Seed157
import CY34Seed158
import CY34Seed159
import CY34Seed160
import CY34Seed161
import CY34Seed162
import CY34Seed163
import CY34Seed164
import CY34Seed165
import CY34Seed166
import CY34Seed167
import CY34Seed168
import CY34Seed169
import CY34Seed170
import CY34Seed171
import CY34Seed172
import CY34Seed173
import CY34Seed174
import CY34Seed175
import CY34Seed176
import CY34Seed177
import CY34Seed178
import CY34Seed179
import CY34Seed180
import CY34Seed181
import CY34Seed182
import CY34Seed183
import CY34Seed184
import CY34Seed185
import CY34Seed186
import CY34Seed187
import CY34Seed188
import CY34Seed189
import CY34Seed190
import CY34Seed191
import CY34Seed192
import CY34Seed193
import CY34Seed194
import CY34Seed195
import CY34Seed196
import CY34Seed197
import CY34Seed198
import CY34Seed199
import CY34Seed200
import CY34Seed201
import CY34Seed202
import CY34Seed203
import CY34Seed204
import CY34Seed205
import CY34Seed206
import CY34Seed207
import CY34Seed208
import CY34Seed209
namespace AK3.KernelTrial.CentralizerY
open AK3.SSeven.QfLongCurvatureWalks AK3.SSeven.QfLongAnnularCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem cy_checked34 {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 4) {a : Fin 210} {w : ℤ}
    (walk : Walk (graph false false) k a a 0 w) : w ≤ ((k : ℤ) - 2) * scale false := by
  fin_cases a
  · exact Seed0.checked_original_walk all_edge_domination lo hi walk
  · exact Seed1.checked_original_walk all_edge_domination lo hi walk
  · exact Seed2.checked_original_walk all_edge_domination lo hi walk
  · exact Seed3.checked_original_walk all_edge_domination lo hi walk
  · exact Seed4.checked_original_walk all_edge_domination lo hi walk
  · exact Seed5.checked_original_walk all_edge_domination lo hi walk
  · exact Seed6.checked_original_walk all_edge_domination lo hi walk
  · exact Seed7.checked_original_walk all_edge_domination lo hi walk
  · exact Seed8.checked_original_walk all_edge_domination lo hi walk
  · exact Seed9.checked_original_walk all_edge_domination lo hi walk
  · exact Seed10.checked_original_walk all_edge_domination lo hi walk
  · exact Seed11.checked_original_walk all_edge_domination lo hi walk
  · exact Seed12.checked_original_walk all_edge_domination lo hi walk
  · exact Seed13.checked_original_walk all_edge_domination lo hi walk
  · exact Seed14.checked_original_walk all_edge_domination lo hi walk
  · exact Seed15.checked_original_walk all_edge_domination lo hi walk
  · exact Seed16.checked_original_walk all_edge_domination lo hi walk
  · exact Seed17.checked_original_walk all_edge_domination lo hi walk
  · exact both_walks_unconditional lo (by omega) (by decide) walk
  · exact Seed19.checked_original_walk all_edge_domination lo hi walk
  · exact Seed20.checked_original_walk all_edge_domination lo hi walk
  · exact Seed21.checked_original_walk all_edge_domination lo hi walk
  · exact Seed22.checked_original_walk all_edge_domination lo hi walk
  · exact Seed23.checked_original_walk all_edge_domination lo hi walk
  · exact Seed24.checked_original_walk all_edge_domination lo hi walk
  · exact Seed25.checked_original_walk all_edge_domination lo hi walk
  · exact Seed26.checked_original_walk all_edge_domination lo hi walk
  · exact Seed27.checked_original_walk all_edge_domination lo hi walk
  · exact Seed28.checked_original_walk all_edge_domination lo hi walk
  · exact Seed29.checked_original_walk all_edge_domination lo hi walk
  · exact Seed30.checked_original_walk all_edge_domination lo hi walk
  · exact Seed31.checked_original_walk all_edge_domination lo hi walk
  · exact Seed32.checked_original_walk all_edge_domination lo hi walk
  · exact Seed33.checked_original_walk all_edge_domination lo hi walk
  · exact Seed34.checked_original_walk all_edge_domination lo hi walk
  · exact Seed35.checked_original_walk all_edge_domination lo hi walk
  · exact Seed36.checked_original_walk all_edge_domination lo hi walk
  · exact Seed37.checked_original_walk all_edge_domination lo hi walk
  · exact Seed38.checked_original_walk all_edge_domination lo hi walk
  · exact Seed39.checked_original_walk all_edge_domination lo hi walk
  · exact Seed40.checked_original_walk all_edge_domination lo hi walk
  · exact Seed41.checked_original_walk all_edge_domination lo hi walk
  · exact Seed42.checked_original_walk all_edge_domination lo hi walk
  · exact Seed43.checked_original_walk all_edge_domination lo hi walk
  · exact Seed44.checked_original_walk all_edge_domination lo hi walk
  · exact Seed45.checked_original_walk all_edge_domination lo hi walk
  · exact Seed46.checked_original_walk all_edge_domination lo hi walk
  · exact Seed47.checked_original_walk all_edge_domination lo hi walk
  · exact Seed48.checked_original_walk all_edge_domination lo hi walk
  · exact Seed49.checked_original_walk all_edge_domination lo hi walk
  · exact Seed50.checked_original_walk all_edge_domination lo hi walk
  · exact Seed51.checked_original_walk all_edge_domination lo hi walk
  · exact Seed52.checked_original_walk all_edge_domination lo hi walk
  · exact Seed53.checked_original_walk all_edge_domination lo hi walk
  · exact Seed54.checked_original_walk all_edge_domination lo hi walk
  · exact Seed55.checked_original_walk all_edge_domination lo hi walk
  · exact Seed56.checked_original_walk all_edge_domination lo hi walk
  · exact Seed57.checked_original_walk all_edge_domination lo hi walk
  · exact Seed58.checked_original_walk all_edge_domination lo hi walk
  · exact Seed59.checked_original_walk all_edge_domination lo hi walk
  · exact Seed60.checked_original_walk all_edge_domination lo hi walk
  · exact Seed61.checked_original_walk all_edge_domination lo hi walk
  · exact Seed62.checked_original_walk all_edge_domination lo hi walk
  · exact Seed63.checked_original_walk all_edge_domination lo hi walk
  · exact Seed64.checked_original_walk all_edge_domination lo hi walk
  · exact Seed65.checked_original_walk all_edge_domination lo hi walk
  · exact Seed66.checked_original_walk all_edge_domination lo hi walk
  · exact Seed67.checked_original_walk all_edge_domination lo hi walk
  · exact Seed68.checked_original_walk all_edge_domination lo hi walk
  · exact Seed69.checked_original_walk all_edge_domination lo hi walk
  · exact Seed70.checked_original_walk all_edge_domination lo hi walk
  · exact Seed71.checked_original_walk all_edge_domination lo hi walk
  · exact Seed72.checked_original_walk all_edge_domination lo hi walk
  · exact Seed73.checked_original_walk all_edge_domination lo hi walk
  · exact Seed74.checked_original_walk all_edge_domination lo hi walk
  · exact Seed75.checked_original_walk all_edge_domination lo hi walk
  · exact Seed76.checked_original_walk all_edge_domination lo hi walk
  · exact Seed77.checked_original_walk all_edge_domination lo hi walk
  · exact Seed78.checked_original_walk all_edge_domination lo hi walk
  · exact Seed79.checked_original_walk all_edge_domination lo hi walk
  · exact Seed80.checked_original_walk all_edge_domination lo hi walk
  · exact Seed81.checked_original_walk all_edge_domination lo hi walk
  · exact Seed82.checked_original_walk all_edge_domination lo hi walk
  · exact Seed83.checked_original_walk all_edge_domination lo hi walk
  · exact Seed84.checked_original_walk all_edge_domination lo hi walk
  · exact Seed85.checked_original_walk all_edge_domination lo hi walk
  · exact Seed86.checked_original_walk all_edge_domination lo hi walk
  · exact Seed87.checked_original_walk all_edge_domination lo hi walk
  · exact Seed88.checked_original_walk all_edge_domination lo hi walk
  · exact Seed89.checked_original_walk all_edge_domination lo hi walk
  · exact Seed90.checked_original_walk all_edge_domination lo hi walk
  · exact Seed91.checked_original_walk all_edge_domination lo hi walk
  · exact Seed92.checked_original_walk all_edge_domination lo hi walk
  · exact Seed93.checked_original_walk all_edge_domination lo hi walk
  · exact Seed94.checked_original_walk all_edge_domination lo hi walk
  · exact Seed95.checked_original_walk all_edge_domination lo hi walk
  · exact Seed96.checked_original_walk all_edge_domination lo hi walk
  · exact Seed97.checked_original_walk all_edge_domination lo hi walk
  · exact Seed98.checked_original_walk all_edge_domination lo hi walk
  · exact Seed99.checked_original_walk all_edge_domination lo hi walk
  · exact Seed100.checked_original_walk all_edge_domination lo hi walk
  · exact Seed101.checked_original_walk all_edge_domination lo hi walk
  · exact Seed102.checked_original_walk all_edge_domination lo hi walk
  · exact Seed103.checked_original_walk all_edge_domination lo hi walk
  · exact Seed104.checked_original_walk all_edge_domination lo hi walk
  · exact Seed105.checked_original_walk all_edge_domination lo hi walk
  · exact Seed106.checked_original_walk all_edge_domination lo hi walk
  · exact Seed107.checked_original_walk all_edge_domination lo hi walk
  · exact Seed108.checked_original_walk all_edge_domination lo hi walk
  · exact Seed109.checked_original_walk all_edge_domination lo hi walk
  · exact Seed110.checked_original_walk all_edge_domination lo hi walk
  · exact Seed111.checked_original_walk all_edge_domination lo hi walk
  · exact Seed112.checked_original_walk all_edge_domination lo hi walk
  · exact Seed113.checked_original_walk all_edge_domination lo hi walk
  · exact Seed114.checked_original_walk all_edge_domination lo hi walk
  · exact Seed115.checked_original_walk all_edge_domination lo hi walk
  · exact Seed116.checked_original_walk all_edge_domination lo hi walk
  · exact Seed117.checked_original_walk all_edge_domination lo hi walk
  · exact Seed118.checked_original_walk all_edge_domination lo hi walk
  · exact Seed119.checked_original_walk all_edge_domination lo hi walk
  · exact Seed120.checked_original_walk all_edge_domination lo hi walk
  · exact Seed121.checked_original_walk all_edge_domination lo hi walk
  · exact Seed122.checked_original_walk all_edge_domination lo hi walk
  · exact Seed123.checked_original_walk all_edge_domination lo hi walk
  · exact Seed124.checked_original_walk all_edge_domination lo hi walk
  · exact Seed125.checked_original_walk all_edge_domination lo hi walk
  · exact Seed126.checked_original_walk all_edge_domination lo hi walk
  · exact Seed127.checked_original_walk all_edge_domination lo hi walk
  · exact Seed128.checked_original_walk all_edge_domination lo hi walk
  · exact Seed129.checked_original_walk all_edge_domination lo hi walk
  · exact Seed130.checked_original_walk all_edge_domination lo hi walk
  · exact Seed131.checked_original_walk all_edge_domination lo hi walk
  · exact Seed132.checked_original_walk all_edge_domination lo hi walk
  · exact Seed133.checked_original_walk all_edge_domination lo hi walk
  · exact Seed134.checked_original_walk all_edge_domination lo hi walk
  · exact Seed135.checked_original_walk all_edge_domination lo hi walk
  · exact Seed136.checked_original_walk all_edge_domination lo hi walk
  · exact Seed137.checked_original_walk all_edge_domination lo hi walk
  · exact Seed138.checked_original_walk all_edge_domination lo hi walk
  · exact Seed139.checked_original_walk all_edge_domination lo hi walk
  · exact Seed140.checked_original_walk all_edge_domination lo hi walk
  · exact Seed141.checked_original_walk all_edge_domination lo hi walk
  · exact Seed142.checked_original_walk all_edge_domination lo hi walk
  · exact Seed143.checked_original_walk all_edge_domination lo hi walk
  · exact Seed144.checked_original_walk all_edge_domination lo hi walk
  · exact Seed145.checked_original_walk all_edge_domination lo hi walk
  · exact Seed146.checked_original_walk all_edge_domination lo hi walk
  · exact Seed147.checked_original_walk all_edge_domination lo hi walk
  · exact Seed148.checked_original_walk all_edge_domination lo hi walk
  · exact Seed149.checked_original_walk all_edge_domination lo hi walk
  · exact Seed150.checked_original_walk all_edge_domination lo hi walk
  · exact Seed151.checked_original_walk all_edge_domination lo hi walk
  · exact Seed152.checked_original_walk all_edge_domination lo hi walk
  · exact Seed153.checked_original_walk all_edge_domination lo hi walk
  · exact Seed154.checked_original_walk all_edge_domination lo hi walk
  · exact both_walks_unconditional lo (by omega) (by decide) walk
  · exact Seed156.checked_original_walk all_edge_domination lo hi walk
  · exact Seed157.checked_original_walk all_edge_domination lo hi walk
  · exact Seed158.checked_original_walk all_edge_domination lo hi walk
  · exact Seed159.checked_original_walk all_edge_domination lo hi walk
  · exact Seed160.checked_original_walk all_edge_domination lo hi walk
  · exact Seed161.checked_original_walk all_edge_domination lo hi walk
  · exact Seed162.checked_original_walk all_edge_domination lo hi walk
  · exact Seed163.checked_original_walk all_edge_domination lo hi walk
  · exact Seed164.checked_original_walk all_edge_domination lo hi walk
  · exact Seed165.checked_original_walk all_edge_domination lo hi walk
  · exact Seed166.checked_original_walk all_edge_domination lo hi walk
  · exact Seed167.checked_original_walk all_edge_domination lo hi walk
  · exact Seed168.checked_original_walk all_edge_domination lo hi walk
  · exact Seed169.checked_original_walk all_edge_domination lo hi walk
  · exact Seed170.checked_original_walk all_edge_domination lo hi walk
  · exact Seed171.checked_original_walk all_edge_domination lo hi walk
  · exact Seed172.checked_original_walk all_edge_domination lo hi walk
  · exact Seed173.checked_original_walk all_edge_domination lo hi walk
  · exact Seed174.checked_original_walk all_edge_domination lo hi walk
  · exact Seed175.checked_original_walk all_edge_domination lo hi walk
  · exact Seed176.checked_original_walk all_edge_domination lo hi walk
  · exact Seed177.checked_original_walk all_edge_domination lo hi walk
  · exact Seed178.checked_original_walk all_edge_domination lo hi walk
  · exact Seed179.checked_original_walk all_edge_domination lo hi walk
  · exact Seed180.checked_original_walk all_edge_domination lo hi walk
  · exact Seed181.checked_original_walk all_edge_domination lo hi walk
  · exact Seed182.checked_original_walk all_edge_domination lo hi walk
  · exact Seed183.checked_original_walk all_edge_domination lo hi walk
  · exact Seed184.checked_original_walk all_edge_domination lo hi walk
  · exact Seed185.checked_original_walk all_edge_domination lo hi walk
  · exact Seed186.checked_original_walk all_edge_domination lo hi walk
  · exact Seed187.checked_original_walk all_edge_domination lo hi walk
  · exact Seed188.checked_original_walk all_edge_domination lo hi walk
  · exact Seed189.checked_original_walk all_edge_domination lo hi walk
  · exact Seed190.checked_original_walk all_edge_domination lo hi walk
  · exact Seed191.checked_original_walk all_edge_domination lo hi walk
  · exact Seed192.checked_original_walk all_edge_domination lo hi walk
  · exact Seed193.checked_original_walk all_edge_domination lo hi walk
  · exact Seed194.checked_original_walk all_edge_domination lo hi walk
  · exact Seed195.checked_original_walk all_edge_domination lo hi walk
  · exact Seed196.checked_original_walk all_edge_domination lo hi walk
  · exact Seed197.checked_original_walk all_edge_domination lo hi walk
  · exact Seed198.checked_original_walk all_edge_domination lo hi walk
  · exact Seed199.checked_original_walk all_edge_domination lo hi walk
  · exact Seed200.checked_original_walk all_edge_domination lo hi walk
  · exact Seed201.checked_original_walk all_edge_domination lo hi walk
  · exact Seed202.checked_original_walk all_edge_domination lo hi walk
  · exact Seed203.checked_original_walk all_edge_domination lo hi walk
  · exact Seed204.checked_original_walk all_edge_domination lo hi walk
  · exact Seed205.checked_original_walk all_edge_domination lo hi walk
  · exact Seed206.checked_original_walk all_edge_domination lo hi walk
  · exact Seed207.checked_original_walk all_edge_domination lo hi walk
  · exact Seed208.checked_original_walk all_edge_domination lo hi walk
  · exact Seed209.checked_original_walk all_edge_domination lo hi walk
#print axioms cy_checked34
end AK3.KernelTrial.CentralizerY
