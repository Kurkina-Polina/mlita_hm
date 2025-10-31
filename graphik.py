import pandas as pd
import matplotlib.pyplot as plt

# Чтение данных без заголовков
df = pd.read_csv('results.csv',
                 header=None,
                 names=['algorithm', 'filename', 'variables', 'clauses', 'result', 'time_us'])

# Сравнение времени работы
plt.figure(figsize=(10, 6))

for algorithm in ['DPLL', 'walkSAT']:
    algo_data = df[df['algorithm'] == algorithm]
    # Среднее время для каждого размера (в миллисекундах)
    avg_times = algo_data.groupby('variables')['time_us'].mean() / 1000
    plt.plot(avg_times.index, avg_times.values,
             label=algorithm, marker='o', linewidth=2)

plt.xlabel('Количество переменных')
plt.ylabel('Время выполнения (мс)')
plt.title('Сравнение DPLL и WalkSAT')
plt.legend()
plt.grid(True, alpha=0.3)
plt.savefig('time_comparison.png', dpi=300, bbox_inches='tight')
plt.show()

# кол-во тестов для каждого размера

for algorithm in ['DPLL', 'walkSAT']:
    algo_data = df[df['algorithm'] == algorithm]
    # Процент выполнения для каждого размера
    group_sizes = algo_data.groupby('variables').size()
    avg_results = (algo_data.groupby('variables')['result'].sum() / group_sizes)*100
    plt.plot(avg_results.index, avg_results.values,
             label=algorithm, marker='o', linewidth=2)

plt.xlabel('Количество переменных')
plt.ylabel('Процент выполнения')
plt.title('Сравнение DPLL и WalkSAT')
plt.legend()
plt.grid(True, alpha=0.3)
plt.savefig('result_comparison.png', dpi=300, bbox_inches='tight')
plt.show()